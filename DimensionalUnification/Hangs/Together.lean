import DimensionalUnification.Hangs.AreaCount
import DimensionalUnification.Hangs.Matter
import DimensionalUnification.Hangs.RecordCone
import DimensionalUnification.Hangs.Unruh

/-!
# The chain with its inputs derived

The core is one theorem with a list of inputs. Here is the same chain for a real metric, with the second law, the perfect reset,
the curvature identities, the focusing of light, the conservation of energy, the horizon's temperature and the area law all taken
off that list. Each is a theorem in another file of this folder. `einstein_iff` says it in any dimension from three up.
`Premises.einstein` starts one step earlier, from a synchronised record. That takes the metric's inverse, its frame, its
signature and the number of its dimensions off the list as well. `Expanding.premises` shows that its premises hold together.

**What it starts from** (`Premises`).
1. A synchronised record with three directions and shared separations (`S6b`).
2. A smooth field of matrices that the record reads: at each point, along the record's count and its three directions, it is an
   interval that sees no more than the record does (`ReadBy`).
3. A scalar field that obeys its wave equation in the metric this gives (`ReadBy.metric`).
4. At each point, a bath at a temperature at which correlations `1/σ` are thermal along the horizon's boost (`IsThermal`). In
   four dimensions these are the vacuum correlations of a massless field.
5. A count of what is registered on a patch of horizon. It adds over parts and has no special place (`Registrations`).

**What it says.** The record holds `n^(9/4)` registrations. There is one `η > 0` such that the count on a horizon is `η` times
area. And every null crossing is approached by finite reversible exchanges, in which a quantum record of entropy `η δA` is cleared
with the heat `δQ` and no waste, **exactly when** the metric's own curvature obeys Einstein's equation with one `Λ` and
`G = 1/(4ħη)`.

**What is still a physical identification** and not a theorem: that the record a crossing leaves is what the horizon registers
(`η δA`), and that the heat of clearing it is the energy that crosses (`δQ`). These are the core's `area_counts` and `heat_eq`.
-/

namespace DimensionalUnification.Together

open MeasureTheory Matrix
open DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Geometry DimensionalUnification.Unruh
open DimensionalUnification.Geometry.Spacetime (Approached)
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-- **Einstein's equation, with the core's inputs derived.** -/
theorem einstein_iff (hd : 3 ≤ d) (F : ScalarField d) {ħ c : ℝ} (hħ : 0 < ħ) (hc : 0 < c) {κ : Vec d → ℝ} (hκ : ∀ p, 0 < κ p)
    (bath : Vec d → ThermalBath) (thermal : ∀ p, IsThermal (fun z => (sep 1 (κ p) z)⁻¹) (ħ / (bath p).kT))
    (N : Registrations (d - 2)) :
    ∃ η : ℝ, 0 < η ∧ (∀ P, (N.count P).toReal = η * (volume P).toReal) ∧
      ((∀ p k, IsNull k → Approached (bath p) (κ p * c * (k ⬝ᵥ (F.spacetime.That p *ᵥ k))) (η * F.spacetime.deltaA c p k)) ↔
        ∃ Λ : ℝ, ∀ a b, einsteinTensor F.metric a b + C Λ * F.metric.g a b =
          C (8 * Real.pi * newtonG ħ η) * F.spacetime.T a b) := by
  obtain ⟨η, hη, harea⟩ := N.count_eq_area
  let K : Scales d := ⟨ħ, hħ, η, hη, c, hc, κ, hκ⟩
  have hbath : ∀ p, bath p = F.spacetime.bath K p := fun p => by
    have h := (bath_unique F.spacetime K p one_pos (bath p)).mp (thermal p)
    revert h
    generalize F.spacetime.bath K p = b'
    generalize bath p = b
    intro h
    cases b; cases b'
    simp only at h
    subst h
    rfl
  refine ⟨η, hη, harea, ?_⟩
  rw [← F.einstein_iff_reversible K hd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [hbath p]
  exact Iff.rfl

/-! ## Starting from the record -/

/-- **A field that a record reads.** `g p` is a matrix at each point `p`, smooth in `p`. `E p` lays the record's count and its `m`
directions out at `p`. Along them `g p` is an interval that sees no more than the record does, in units where a tick of the count
has interval `-1`. -/
structure ReadBy {m : ℕ} (T : ℝ) (L : Fin m → ℝ) (g : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) where
  smooth : ∀ a b, ContDiff ℝ ∞ fun p => g p a b
  E : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  interval : ∀ p, RecordCone.RecordInterval T L ((E p)ᵀ * g p * E p)
  tick : ∀ p, ((E p)ᵀ * g p * E p) 0 0 = -1

namespace ReadBy

variable {m : ℕ} {T : ℝ} {L : Fin m → ℝ} {g : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  (R : ReadBy T L g) (sync : 0 < T ∧ ∀ X, T = L X)

include R sync

/-- In the record's own directions the field is Minkowski's matrix. -/
theorem orthonormal (p : Vec (m + 1)) : (R.E p)ᵀ * g p * R.E p = minkowskiMatrix (m + 1) :=
  ((R.interval p).minkowski_iff sync.1 (fun X => sync.2 X ▸ sync.1) (R.tick p)).2 sync.2

theorem det_ne_zero (p : Vec (m + 1)) : (R.E p).det ≠ 0 ∧ (g p).det ≠ 0 := by
  have h := congrArg det (R.orthonormal sync p)
  have hη : (minkowskiMatrix (m + 1)).det ≠ 0 := by
    rw [minkowskiMatrix, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> norm_num
  rw [det_mul, det_mul, det_transpose] at h
  rw [← h] at hη
  exact ⟨right_ne_zero_of_mul hη, right_ne_zero_of_mul (left_ne_zero_of_mul hη)⟩

theorem symmetric (p : Vec (m + 1)) : (g p).IsSymm := by
  have hE : IsUnit (R.E p).det := isUnit_iff_ne_zero.mpr (R.det_ne_zero sync p).1
  have hEt : IsUnit (R.E p)ᵀ.det := by rwa [det_transpose]
  have h : (R.E p)ᵀ * (g p)ᵀ * R.E p = (R.E p)ᵀ * g p * R.E p := by
    have := (R.interval p).symm.eq
    rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at this
  have h1 := congrArg (· * (R.E p)⁻¹) h
  simp only [mul_nonsing_inv_cancel_right _ _ hE] at h1
  have h2 := congrArg (((R.E p)ᵀ)⁻¹ * ·) h1
  simp only [nonsing_inv_mul_cancel_left _ _ hEt] at h2
  exact h2

/-- **The metric.** The field is symmetric and has an inverse because the record that reads it is synchronised. -/
def metric : Metric (m + 1) := Metric.ofComponents g R.smooth (R.symmetric sync) fun p => (R.det_ne_zero sync p).2

/-- **The record's directions are its frame.** So it has one direction of time and `m` of space. -/
def frame (p : Vec (m + 1)) : PointFrame (R.metric sync) p where
  E := R.E p
  orthonormal := R.orthonormal sync p

end ReadBy

open DimensionalUnification.S6b Finset

variable {n : ℕ} [NeZero n] {L : Fin 3 → ℕ} [∀ X, NeZero (L X)] {record : (Fin 3 → ZMod n) → Phase L} {ζ : Fin 3 → ℂ}

/-- In a synchronised record the count of every registration is the extent of every direction. -/
theorem synchronised (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ a ∈ univ.image record, ∀ X,
      Separates (ζ X) (L X) (univ.filter (record · = a)).card ∧ NoWinding (ζ X) (univ.filter (record · = a)).card)
    {r : Phase L} (hr : r ∈ univ.image record) :
    0 < ((univ.filter (record · = r)).card : ℝ) ∧ ∀ X, ((univ.filter (record · = r)).card : ℝ) = (L X : ℝ) := by
  have hT : 0 < (univ.filter (record · = r)).card := by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hr
    exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
  exact ⟨by exact_mod_cast hT, fun X => by
    exact_mod_cast (count_eq_extent (hζ X) (Nat.pos_of_ne_zero (NeZero.ne _)) hT).1 (hsync r hr X)⟩

/-- **Everything that the chain from a record to Einstein's equation starts from.** -/
structure Premises where
  /-- A record of `n³` histories. -/
  n : ℕ
  [n_ne : NeZero n]
  many : 1 < n
  /-- It has three directions, with these extents. -/
  L : Fin 3 → ℕ
  [L_ne : ∀ X, NeZero (L X)]
  record : (Fin 3 → ZMod n) → Phase L
  ζ : Fin 3 → ℂ
  root : ∀ X, IsPrimitiveRoot (ζ X) (L X)
  /-- It is synchronised: along each direction, a registration's own count separates the phases and does not wind. -/
  sync : ∀ a ∈ univ.image record, ∀ X,
    Separates (ζ X) (L X) (univ.filter (record · = a)).card ∧ NoWinding (ζ X) (univ.filter (record · = a)).card
  r : Phase L
  written : r ∈ univ.image record
  /-- Every phase that a registration's own count passes through is written. -/
  shared : SeparationsShared (univ.image record : Set (Phase L)) (univ.filter (record · = r)).card
  /-- A smooth field that the record reads as an interval, at each point. -/
  g : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ
  reads : ReadBy (m := 3) ((univ.filter (record · = r)).card : ℝ) (fun X => (L X : ℝ)) g
  /-- Matter: a scalar field that obeys its wave equation. -/
  φ : Scalar 4
  U : ℝ → ℝ
  smooth : ContDiff ℝ ∞ U
  obeys : wave (reads.metric (synchronised root sync written)) φ = after (deriv U) (smooth_deriv smooth) φ
  ħ : ℝ
  ħ_pos : 0 < ħ
  /-- The weight of the small patch of horizon at each crossing (`AreaCount`). -/
  c : ℝ
  c_pos : 0 < c
  /-- The strength of the boost at each point. -/
  κ : Vec 4 → ℝ
  κ_pos : ∀ p, 0 < κ p
  /-- The bath at each point is one at whose temperature the massless vacuum is thermal along the boost. -/
  bath : Vec 4 → ThermalBath
  thermal : ∀ p, IsThermal (fun z => (sep 1 (κ p) z)⁻¹) (ħ / (bath p).kT)
  /-- What is registered on a patch of horizon adds over its parts and has no special place. -/
  registered : Registrations 2

namespace Premises

attribute [instance] n_ne L_ne

variable (S : Premises)

/-- The matter, with the metric and the frame that the record gives. -/
def matter : ScalarField 4 where
  metric := S.reads.metric (synchronised S.root S.sync S.written)
  frame := S.reads.frame (synchronised S.root S.sync S.written)
  φ := S.φ
  U := S.U
  smooth := S.smooth
  obeys := S.obeys

/-- The energy that crosses the horizon at `p` along `k`. -/
def heat (p k : Vec 4) : ℝ := S.κ p * S.c * (k ⬝ᵥ (S.matter.spacetime.That p *ᵥ k))

/-- The change of the horizon's area at `p` along `k`, from the focusing of light by the metric's own curvature. -/
def area (p k : Vec 4) : ℝ := S.matter.spacetime.deltaA S.c p k

/-- **From a record to Einstein's equation.** Synchronisation does two jobs. It makes the number of registrations `n^(9/4)`. And
it makes the field that the record reads a metric with one direction of time and three of space. What is registered on a horizon is
then `η` times its area, and every null crossing is a limit of finite reversible exchanges, each clearing a quantum record of
entropy `η δA` with the heat that crosses and no waste, **exactly when** the metric obeys Einstein's equation. -/
theorem einstein :
    Real.logb S.n (univ.image S.record).card = 9 / 4 ∧
      ∃ η : ℝ, 0 < η ∧ (∀ P, (S.registered.count P).toReal = η * (volume P).toReal) ∧
        ((∀ p k, IsNull k → Approached (S.bath p) (S.heat p k) (η * S.area p k)) ↔
          ∃ Λ : ℝ, ∀ a b, einsteinTensor S.matter.metric a b + C Λ * S.matter.metric.g a b =
            C (8 * Real.pi * newtonG S.ħ η) * S.matter.spacetime.T a b) :=
  ⟨(nine_fourths_of_sync S.many S.record S.root S.sync S.written S.shared).1,
    einstein_iff (by norm_num) S.matter S.ħ_pos S.c_pos S.κ_pos S.bath S.thermal S.registered⟩

end Premises

end

end DimensionalUnification.Together

#print axioms DimensionalUnification.Together.einstein_iff
#print axioms DimensionalUnification.Together.Premises.einstein
