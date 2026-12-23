import DimensionalUnification.Record

/-!
# 3. Gravity: Einstein's equation says that no record is wasted

What crosses a horizon is recorded in the whole. To clear a record costs heat: at least the temperature times its entropy, by the second
law. What is paid beyond that is **waste** (`Crossing.waste`).

* `einstein_iff_nothing_wasted`: **no crossing wastes heat exactly when Einstein's equation holds**, with one `Λ` and `G = 1 / (4 ħ s)`, where
  `s` is the entropy to each unit of area.

`Horizons` lists all that is taken. Two of its fields join the halves: the heat that crosses is the heat of clearing the record
(`heat_eq`), and area counts what is recorded (`area_counts`). The others are known physics, for a small patch of horizon through each
point along each light ray `k`: the energy that crosses is `κ c T(k,k)`, light is focused so that the area changes by `c R(k,k)`, the
temperature is Unruh's `ħκ/2π`, energy is conserved, and curvature obeys the Bianchi identity. The argument is Jacobson's (1995).
-/

namespace DimensionalUnification

open Matrix

noncomputable section

/-! ## The light cone fixes the metric -/

/-- Minkowski's metric in `d` dimensions, time first. -/
def η (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then -1 else 1

variable {d : ℕ}

/-- `A(k, k)`. -/
def on (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin d → ℝ) : ℝ := k ⬝ᵥ A *ᵥ k

/-- A direction of light. -/
def IsNull (k : Fin d → ℝ) : Prop := on (η d) k = 0 ∧ k ≠ 0

/-- A symmetric matrix that vanishes on every light ray is a multiple of the metric. -/
theorem eq_smul_of_null (hd : 3 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (h : ∀ k, IsNull k → on A k = 0) :
    ∃ f : ℝ, A = f • η d := by
  let o : Fin d := ⟨0, by omega⟩
  let ray (a b c : ℝ) (i j : Fin d) : Fin d → ℝ := Pi.single o a + Pi.single i b + Pi.single j c
  have ev : ∀ {B : Matrix (Fin d) (Fin d) ℝ}, B.IsSymm → ∀ a b c i j, on B (ray a b c i j) =
      a ^ 2 * B o o + b ^ 2 * B i i + c ^ 2 * B j j + 2 * a * b * B o i + 2 * a * c * B o j + 2 * b * c * B i j := by
    intro B hB a b c i j
    simp only [on, ray, mulVec_add, dotProduct_add, add_dotProduct, mulVec_single, single_dotProduct, Pi.smul_apply, col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hB.apply o i, hB.apply o j, hB.apply i j]
    ring
  have hη : (η d).IsSymm := isSymm_diagonal _
  have null : ∀ {a b c : ℝ} {i j : Fin d}, i ≠ o → j ≠ o → i ≠ j → a ≠ 0 → a ^ 2 = b ^ 2 + c ^ 2 → on A (ray a b c i j) = 0 := by
    intro a b c i j hi hj hij ha e
    have i0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have j0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    refine h _ ⟨?_, fun h0 => ha ?_⟩
    · rw [ev hη]
      simp only [η, diagonal_apply_eq, diagonal_apply_ne _ hi.symm, diagonal_apply_ne _ hj.symm, diagonal_apply_ne _ hij, i0, j0,
        ite_false, show o.val = 0 from rfl, ite_true]
      linarith
    · simpa [ray, hi.symm, hj.symm] using congrFun h0 o
  have other : ∀ i : Fin d, ∃ j, j ≠ o ∧ j ≠ i := fun i => by
    by_cases h1 : i.val = 1
    · exact ⟨⟨2, by omega⟩, by simp [o, Fin.ext_iff], by simp [Fin.ext_iff, h1]⟩
    · exact ⟨⟨1, by omega⟩, by simp [o, Fin.ext_iff], by simpa [Fin.ext_iff] using Ne.symm h1⟩
  have time : ∀ i, i ≠ o → A i i = -A o o ∧ A o i = 0 := fun i hi => by
    obtain ⟨j, hj, hji⟩ := other i
    have e1 := null (a := 1) (b := 1) (c := 0) hi hj hji.symm one_ne_zero (by norm_num)
    have e2 := null (a := 1) (b := -1) (c := 0) hi hj hji.symm one_ne_zero (by norm_num)
    rw [ev hA] at e1 e2
    constructor <;> linarith
  refine ⟨-A o o, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, η, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = o
    · subst hi; simp [o]
    · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this, (time i hi).1]
  · rw [ite_eq_right hij, mul_zero]
    by_cases hi : i = o
    · subst hi; exact (time j (Ne.symm hij)).2
    by_cases hj : j = o
    · subst hj; rw [← hA.apply]; exact (time i hi).2
    · have e := null (a := 5) (b := 3) (c := 4) hi hj hij (by norm_num) (by norm_num)
      rw [ev hA, (time i hi).1, (time j hj).1, (time i hi).2, (time j hj).2] at e
      linarith

/-! ## Heat -/

/-- **One crossing**, at temperature `kT`: a record in a state of the whole, and the heat that it takes to clear it. -/
structure Crossing (kT : ℝ) where
  /-- The state of the whole. -/
  ψ : State → ℂ
  unit : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1
  /-- The modes that are read, and those that hold what is read. -/
  (m N : ℕ)
  [pos : NeZero N]
  (p q : Fin m → Nat.Primes)
  distinct : p.Injective
  apart : ∀ X Y, p X ≠ q Y
  holds : Holds N p q ψ
  heat : ℝ
  /-- The second law. -/
  second_law : kT * -∑ c, born N p ψ c * Real.log (born N p ψ c) ≤ heat

namespace Crossing

variable {kT : ℝ} (X : Crossing kT)

attribute [instance] Crossing.pos

/-- The entropy of the record. -/
def recorded : ℝ := -∑ c, born X.N X.p X.ψ c * Real.log (born X.N X.p X.ψ c)

/-- The heat paid beyond the least possible. -/
def waste : ℝ := X.heat - kT * X.recorded

theorem waste_nonneg : 0 ≤ X.waste := sub_nonneg.2 X.second_law

/-- What is seen of the whole at a crossing is the record. -/
theorem view_eq : view X.N X.p X.ψ = diagonal fun c => (born X.N X.p X.ψ c : ℂ) := record X.distinct X.apart X.holds

end Crossing

/-! ## Gravity -/

/-- **All that is taken**, at every point `x` of `M` and along every light ray `k`. -/
structure Horizons (M : Type*) (d : ℕ) where
  /-- Energy and momentum, and Ricci's curvature, in a frame at each point. -/
  (T R : M → Matrix (Fin d) (Fin d) ℝ)
  T_symm : ∀ x, (T x).IsSymm
  R_symm : ∀ x, (R x).IsSymm
  /-- Energy is conserved, and curvature obeys the Bianchi identity. All that is used: if `α T - R` is a multiple `f` of the metric
  at each point, then `f + ½ tr R` is one constant. -/
  bianchi : ∀ (α : ℝ) (f : M → ℝ), (∀ x, α • T x = R x + f x • η d) → ∃ Λ, ∀ x, f x + 1 / 2 * (η d * R x).trace = Λ
  /-- Planck's constant, the entropy to each unit of area, and the size of a patch. -/
  (ħ s c : ℝ)
  (ħ_pos : 0 < ħ) (s_pos : 0 < s) (c_pos : 0 < c)
  /-- How fast each horizon accelerates. -/
  κ : M → ℝ
  κ_pos : ∀ x, 0 < κ x
  /-- What crosses, at Unruh's temperature. -/
  crossing : ∀ x k, IsNull k → Crossing (ħ * κ x / (2 * Real.pi))
  /-- **The energy that crosses is the heat of clearing the record.** -/
  heat_eq : ∀ x k hk, κ x * c * on (T x) k = (crossing x k hk).heat
  /-- **Area counts what is recorded.** The change of area is `c R(k,k)`. -/
  area_counts : ∀ x k hk, s * (c * on (R x) k) = (crossing x k hk).recorded

namespace Horizons

variable {M : Type*} (H : Horizons M d)

/-- Newton's constant. -/
def G : ℝ := 1 / (4 * H.ħ * H.s)

/-- Waste is how far a light ray is from Einstein's equation. -/
theorem waste_eq (x : M) (k : Fin d → ℝ) (hk : IsNull k) :
    (H.crossing x k hk).waste = H.ħ * H.κ x * H.s * H.c / (2 * Real.pi) * on ((8 * Real.pi * H.G) • H.T x - H.R x) k := by
  have := H.ħ_pos.ne'
  have := H.s_pos.ne'
  rw [Crossing.waste, ← H.heat_eq, ← H.area_counts]
  simp only [on, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, G]
  field_simp
  ring

/-- **THEOREM** (gravity from records in the whole). No crossing wastes heat exactly when Einstein's equation holds. -/
theorem einstein_iff_nothing_wasted (hd : 3 ≤ d) :
    (∀ x k hk, (H.crossing x k hk).waste = 0) ↔
      ∃ Λ : ℝ, ∀ x, H.R x - (1 / 2 * (η d * H.R x).trace) • η d + Λ • η d = (8 * Real.pi * H.G) • H.T x := by
  have pos : ∀ x, H.ħ * H.κ x * H.s * H.c / (2 * Real.pi) ≠ 0 := fun x => by
    have := H.ħ_pos; have := H.s_pos; have := H.c_pos; have := H.κ_pos x
    positivity
  simp only [waste_eq, mul_eq_zero, pos, false_or]
  constructor
  · intro h
    choose f hf using fun x => eq_smul_of_null hd (((H.T_symm x).smul _).sub (H.R_symm x)) (h x)
    obtain ⟨Λ, hΛ⟩ := H.bianchi _ f fun x => (eq_add_of_sub_eq' (hf x))
    refine ⟨Λ, fun x => ?_⟩
    rw [eq_add_of_sub_eq' (hf x), ← hΛ x]
    module
  · rintro ⟨Λ, h⟩ x k hk
    have e : (8 * Real.pi * H.G) • H.T x - H.R x = (Λ - 1 / 2 * (η d * H.R x).trace) • η d := by rw [← h x]; module
    rw [e, on, smul_mulVec, dotProduct_smul, show k ⬝ᵥ η d *ᵥ k = 0 from hk.1, smul_zero]

end Horizons

end

end DimensionalUnification

#print axioms DimensionalUnification.Horizons.einstein_iff_nothing_wasted
