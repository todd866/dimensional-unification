import DimensionalUnification.Record

/-!
# 3. Gravity: Einstein's equation says that no record is wasted

What crosses a horizon is recorded in the whole. There is one state for every crossing, and the rest of the whole says which crossing it
is. The energy that crosses is heat, and by the second law it is at least the temperature times the entropy of the record. What is
dissipated beyond that is **waste** (`Horizons.waste`).

* `every_amount`: **one state is enough**, whatever entropy each crossing takes. So `Horizons` asks for nothing impossible of the whole.
* `einstein_iff_nothing_wasted`: **no crossing wastes heat exactly when Einstein's equation holds**, with one `Λ` and `G = 1 / (4 ħ s)`, where
  `s` is the entropy to each unit of area.

`Horizons` lists all that is taken. Two of its fields join the halves: the energy that crosses covers the heat cost of the record (`second_law`),
and area counts what is recorded (`area_counts`). The others are known physics, for a small patch of horizon through each point along each
light ray `k`: the energy that crosses is `κ T(k,k)`, the temperature is Unruh's `ħκ/2π`, light is focused so that the area changes by
`R(k,k)`, energy is conserved, and curvature obeys the Bianchi identity. The observer's acceleration `κ` is on both sides of the second
law, so it drops out and is not taken. The length of `k` is the size of the patch. The argument is Jacobson's (1995).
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

/-! ## What crosses -/

/-- **One crossing**: a record in the state `ψ` of the whole. -/
structure Crossing (ψ : State → ℂ) where
  /-- The modes that are read, and those that hold what is read. -/
  (m N : ℕ)
  [pos : NeZero N]
  (p q : Fin m → Nat.Primes)
  distinct : p.Injective
  disjoint : ∀ X Y, p X ≠ q Y
  /-- The phases of the rest of the whole. They say which crossing it is. -/
  rest : State
  unit : ∫ θ, Complex.normSq (given p q ψ rest θ) ∂haar = 1
  holds : Holds N p q (given p q ψ rest)

namespace Crossing

variable {ψ : State → ℂ} (X : Crossing ψ)

attribute [instance] Crossing.pos

/-- The conditional state of the whole, given the rest of it at the crossing. -/
abbrev state : State → ℂ := given X.p X.q ψ X.rest

/-- The Shannon entropy of the record. -/
def recorded : ℝ := -∑ c, born X.N X.p X.state c * Real.log (born X.N X.p X.state c)

/-- What is seen of the whole at a crossing is the record. -/
theorem view_eq : view X.N X.p X.state = diagonal fun c => (born X.N X.p X.state c : ℂ) := record X.distinct X.disjoint X.holds

/-- **THEOREM** (one state is enough). There is one state of the whole with a crossing for every amount of entropy. -/
theorem every_amount : ∃ ψ : State → ℂ, Measurable ψ ∧ (∀ θ, ‖ψ θ‖ ≤ 1) ∧ ∀ S, 0 ≤ S → ∃ X : Crossing ψ, X.recorded = S := by
  let p : Fin 1 → Nat.Primes := fun _ => ⟨2, Nat.prime_two⟩
  let q : Fin 1 → Nat.Primes := fun _ => ⟨3, Nat.prime_three⟩
  have hp : p.Injective := Function.injective_of_subsingleton _
  have hpq : ∀ X Y, p X ≠ q Y := fun _ _ h => by simpa [p, q] using congrArg Subtype.val h
  obtain ⟨ψ, hm, hb, h⟩ := one_state hp (Function.injective_of_subsingleton q) hpq
  refine ⟨ψ, hm, hb, fun S hS => ?_⟩
  -- go from a certain reading to a uniform distribution, over enough readings
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp S)
  have : NeZero n := ⟨by rintro rfl; exact (Real.exp_pos S).not_ge (by simpa using hn)⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  let P (t : ℝ) (c : Fin 1 → ZMod n) : ℝ := (1 - t) * (if c = 0 then 1 else 0) + t * (n : ℝ)⁻¹
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ : S ∈ (fun t => ∑ c, Real.negMulLog (P t c)) '' Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (by unfold P; fun_prop) ⟨?_, ?_⟩
    · refine (Finset.sum_eq_zero fun c _ => ?_).trans_le hS
      by_cases hc : c = 0 <;> simp [P, hc]
    · have : ∑ c, Real.negMulLog (P 1 c) = Real.log n := by simp [P, Real.negMulLog, hn0]
      exact ((Real.le_log_iff_exp_le (by positivity)).2 hn).trans_eq this.symm
  obtain ⟨φ, h1, h2, h3⟩ := h n (P t)
    (fun c => by have := sub_nonneg.2 t1; unfold P; split_ifs <;> positivity) (by simp [P, Finset.sum_add_distrib, mul_left_comm, hn0])
  exact ⟨⟨1, n, p, q, hp, hpq, φ, h2, h1⟩, by simp [recorded, state, h3, ← ht, Real.negMulLog]⟩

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
  /-- Planck's constant, and the entropy to each unit of area. -/
  (ħ s : ℝ)
  (ħ_pos : 0 < ħ) (s_pos : 0 < s)
  /-- **The state of the whole**: one, for every crossing. -/
  ψ : State → ℂ
  /-- What crosses. -/
  crossing : M → ∀ k, IsNull k → Crossing ψ
  /-- **The second law**: the energy that crosses is at least Unruh's temperature times the entropy of the record. -/
  second_law : ∀ x k hk, ħ / (2 * Real.pi) * (crossing x k hk).recorded ≤ on (T x) k
  /-- **Area counts what is recorded.** The change of area is `R(k,k)`. -/
  area_counts : ∀ x k hk, s * on (R x) k = (crossing x k hk).recorded

namespace Horizons

variable {M : Type*} (H : Horizons M d)

/-- Newton's constant. -/
def G : ℝ := 1 / (4 * H.ħ * H.s)

/-- The dissipated heat: what crosses beyond the least that the second law allows. -/
def waste (x : M) (k : Fin d → ℝ) (hk : IsNull k) : ℝ := on (H.T x) k - H.ħ / (2 * Real.pi) * (H.crossing x k hk).recorded

theorem waste_nonneg (x : M) (k : Fin d → ℝ) (hk : IsNull k) : 0 ≤ H.waste x k hk := sub_nonneg.2 (H.second_law x k hk)

/-- Waste is how far a light ray is from Einstein's equation. -/
theorem waste_eq (x : M) (k : Fin d → ℝ) (hk : IsNull k) :
    H.waste x k hk = H.ħ * H.s / (2 * Real.pi) * on ((8 * Real.pi * H.G) • H.T x - H.R x) k := by
  have := H.ħ_pos.ne'
  have := H.s_pos.ne'
  rw [waste, ← H.area_counts]
  simp only [on, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, G]
  field_simp
  ring

/-- **THEOREM** (gravity from records in the whole). No crossing wastes heat exactly when Einstein's equation holds. -/
theorem einstein_iff_nothing_wasted (hd : 3 ≤ d) :
    (∀ x k hk, H.waste x k hk = 0) ↔
      ∃ Λ : ℝ, ∀ x, H.R x - (1 / 2 * (η d * H.R x).trace) • η d + Λ • η d = (8 * Real.pi * H.G) • H.T x := by
  have pos : H.ħ * H.s / (2 * Real.pi) ≠ 0 := by have := H.ħ_pos; have := H.s_pos; positivity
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

#print axioms DimensionalUnification.Crossing.every_amount
#print axioms DimensionalUnification.Horizons.einstein_iff_nothing_wasted
