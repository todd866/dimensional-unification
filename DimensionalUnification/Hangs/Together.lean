import DimensionalUnification.Hangs.AreaCount
import DimensionalUnification.Hangs.Matter
import DimensionalUnification.Hangs.Unruh

/-!
# The chain with its inputs derived

The core is one theorem with a list of inputs. `einstein_iff` below is the same chain for a real metric, with the second law, the
perfect reset, the curvature identities, the focusing of light, the conservation of energy, the horizon's temperature and the
area law all taken off that list. Each is a theorem in another file of this folder.

**What it starts from.**
1. A smooth metric with an orthonormal frame at each point, in `d ≥ 3` dimensions.
2. A scalar field on it that obeys its wave equation (`ScalarField`).
3. At each point, a bath at the temperature at which the vacuum is thermal along the horizon's boost (`IsThermal`). Its
   correlations depend on the interval alone.
4. A count of what is registered on a patch of horizon. It adds over parts and has no special place (`Registrations`).

**What it says.** There is one `η > 0` such that the count is `η` times area. Every null crossing can be approached by finite
reversible exchanges in which a quantum record is cleared, so that the record holds the entropy `η δA`, its heat is the energy
`δQ` that crosses, and nothing is wasted, **exactly when** the metric's own curvature obeys Einstein's equation with one `Λ` and
`G = 1/(4ħη)`.

**What is still a physical identification** and not a theorem: that the record a crossing leaves is what the horizon registers
(`η δA`), and that the heat of clearing it is the energy that crosses (`δQ`). These are the core's `area_counts` and `heat_eq`.
-/

namespace DimensionalUnification.Together

open MeasureTheory Matrix
open DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Geometry DimensionalUnification.Unruh

noncomputable section

variable {d : ℕ}

/-- The crossing at `p` along `k`, with bath `b`: finite reversible exchanges come as close as we like to clearing a quantum record
of entropy `S` with the heat `Q` and no waste. -/
def Approached (b : ThermalBath) (Q S : ℝ) : Prop :=
  ∀ ε > 0, ∃ X : Spacetime.FiniteCrossing b, |X.recorded - S| < ε ∧ |X.heat - Q| < ε ∧ X.left < ε ∧ X.waste < ε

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

end

end DimensionalUnification.Together

#print axioms DimensionalUnification.Together.einstein_iff
