import DimensionalUnification.Hangs.ForwardOnly

/-!
# An approximate record

`ForwardOnly` shows that a state whose energy is never negative is never exactly aligned (`never_aligned`), so the exact record of
`RecordIsAlignment.aligned_view` is about a state that is zero. It also shows that a little weight `ε` out of alignment leaves no
interference above `2 √ε` (`nearly_aligned`). This file takes that bound to the entropy of the view, and then shows that states with no
negative energy come as near to a full record as we like.

* `miss`: the weight of the state outside the window where its holders are aligned.
* `view_near`: every entry of the view is within `2 √ε` of the record, the diagonal matrix of the Born weights.
* `record_of_miss_zero`, `aligned_view'`: with nothing out of alignment (almost everywhere is enough) the view is the record. So
  `aligned_view` is the case `ε = 0`.
* `entropy_purity`, `entropy_le_log_card`: for any view with trace `1`, the entropy is at least `- log` of the sum of the squared entries,
  and at most `log` of the number of readings. These are elementary (`log x ≤ x - 1`); no continuity theorem for entropy is used.
* `view_entropy`: with the weight `ε` out of alignment, the entropy of the view is at least `- log (∑ c, P c ^ 2 + 4 ε M ^ 2)`, where `P`
  are the Born weights and `M = N ^ d` is the number of readings.
* `uniform_entropy`: if the Born weights are also uniform, `|S - d log N| ≤ 4 ε M ^ 3`. Alignment alone does not make the weights uniform:
  that is a separate hypothesis.
* `forward_record`: for every `δ > 0` there is a normalised state of the forward whole whose view has every entry within `δ` of the
  record, and entropy within `δ` of `d log N`. It is built from the blank holders of `MakingARecord` turned smoothly, raised and brought
  into the forward whole by `forward_near`, and normalised.

**Not shown.** The energy price. `forward_near` finds the level `m` by density (Stone and Weierstrass), with no rate. A bound on `m` for a
given `ε` needs a rate at which sums of finitely many levels approach the aligned start state, which jumps at the edges of its window. No
such rate is proved here, so nothing is said about how large `log m` must be. The factor `M ^ 3` in `uniform_entropy` comes from summing
an entrywise bound and is not claimed to be sharp. Nothing here is about a temperature.
-/

namespace DimensionalUnification.ApproxRecord

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open DimensionalUnification.MakingARecord DimensionalUnification.WhatWrites DimensionalUnification.RecordIsAlignment
open DimensionalUnification.ForwardOnly
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

/-! ## Entropy from the squared entries -/

section Purity

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem mul_log_le {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) : x * Real.log x ≤ x * (x / T - 1 + Real.log T) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · refine mul_le_mul_of_nonneg_left ?_ hx.le
    have := Real.log_le_sub_one_of_pos (div_pos hx hT)
    rw [Real.log_div hx.ne' hT.ne'] at this
    linarith

theorem neg_mul_log_le {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M) : -(x * Real.log x) ≤ 1 / M - x + x * Real.log M := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul, neg_zero, sub_zero, add_zero]
    positivity
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (M * x) by positivity)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hM.ne' hx.ne'] at h
    have h3 := mul_le_mul_of_nonneg_left h hx.le
    have e : x * (1 / (M * x) - 1) = 1 / M - x := by field_simp
    have e2 : x * (0 - (Real.log M + Real.log x)) = -(x * Real.log x) - x * Real.log M := by ring
    rw [e, e2] at h3
    linarith

theorem sum_eigenvalues {ρ : Matrix B B ℂ} (h : ρ.IsHermitian) : ∑ i, h.eigenvalues i = ∑ i, (ρ i i).re := by
  have := congrArg Complex.re h.trace_eq_sum_eigenvalues
  rw [trace, Complex.re_sum, Complex.re_sum] at this
  simpa using this.symm

theorem sum_sq_eigenvalues {ρ : Matrix B B ℂ} (h : ρ.IsHermitian) :
    ∑ i, h.eigenvalues i ^ 2 = ∑ i, ∑ j, ‖ρ i j‖ ^ 2 := by
  have e1 : (ρ * ρ).trace = ∑ i, ((h.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp [sq]
  have e2 : (ρ * ρ).trace = ∑ i, ∑ j, ((‖ρ i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show ρ i j * ρ j i = _
    rw [← h.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have := e1.symm.trans e2
  exact_mod_cast this

/-- **THEOREM** (entropy from the squared entries). A view with trace `1` has entropy at least `- log` of the sum of its squared
entries. -/
theorem entropy_purity {ρ : Matrix B B ℂ} (hρ : ρ.PosSemidef) (tr : ∑ i, (ρ i i).re = 1) {T : ℝ}
    (hT : ∑ i, ∑ j, ‖ρ i j‖ ^ 2 ≤ T) : -Real.log T ≤ Cut.entropy hρ.isHermitian := by
  set e := hρ.isHermitian.eigenvalues with he
  have s1 : ∑ i, e i = 1 := (sum_eigenvalues hρ.isHermitian).trans tr
  have e0 : ∀ i, 0 ≤ e i := hρ.eigenvalues_nonneg
  set P := ∑ i, e i ^ 2 with hPdef
  have hPT : P ≤ T := (sum_sq_eigenvalues hρ.isHermitian).trans_le hT
  have hP : 0 < P := by
    by_contra hle
    push Not at hle
    have z : ∀ i, e i = 0 := fun i => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (e i))).1
        (le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg _)) i (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 h0
    simp [z] at s1
  have key : ∑ i, e i * Real.log (e i) ≤ Real.log P := by
    calc _ ≤ ∑ i, e i * (e i / P - 1 + Real.log P) := Finset.sum_le_sum fun i _ => mul_log_le (e0 i) hP
      _ = Real.log P := by
        have : ∀ i, e i * (e i / P - 1 + Real.log P) = e i ^ 2 / P - e i + e i * Real.log P := fun i => by ring
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, s1, div_self hP.ne']
        ring
  rw [Cut.entropy]
  have := Real.log_le_log hP hPT
  linarith

/-- **THEOREM**. A view with trace `1` has entropy at most `log` of the number of readings. -/
theorem entropy_le_log_card {ρ : Matrix B B ℂ} (hρ : ρ.PosSemidef) (tr : ∑ i, (ρ i i).re = 1) :
    Cut.entropy hρ.isHermitian ≤ Real.log (Fintype.card B) := by
  set e := hρ.isHermitian.eigenvalues with he
  have s1 : ∑ i, e i = 1 := (sum_eigenvalues hρ.isHermitian).trans tr
  have e0 : ∀ i, 0 ≤ e i := hρ.eigenvalues_nonneg
  have hM : (0 : ℝ) < Fintype.card B := by
    rcases isEmpty_or_nonempty B with hB | hB
    · simp at tr
    · exact_mod_cast Fintype.card_pos
  rw [Cut.entropy, ← Finset.sum_neg_distrib]
  calc _ ≤ ∑ i, (1 / (Fintype.card B : ℝ) - e i + e i * Real.log (Fintype.card B)) :=
        Finset.sum_le_sum fun i _ => neg_mul_log_le (e0 i) hM
    _ = Real.log (Fintype.card B) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, s1, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one_div_cancel hM.ne']
      ring

end Purity

/-! ## The misalignment weight and the view -/

variable {d N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes} {ψ : State → ℂ}

/-- Where the holders `q` are aligned with the modes `p`, up to the fixed turns `s`. -/
def window (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (s : Fin d → ModePhase) : Set State :=
  {θ | ∀ X, step N (θ (q X) - θ (p X) - s X) = 0}

/-- **The weight out of alignment.** -/
def miss (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (s : Fin d → ModePhase) (ψ : State → ℂ) : ℝ :=
  ∫ θ in (window N p q s)ᶜ, Complex.normSq (ψ θ) ∂haar

theorem measurableSet_window (p q : Fin d → Nat.Primes) (s : Fin d → ModePhase) : MeasurableSet (window N p q s) := by
  rw [window, Set.ofPred_forall]
  refine MeasurableSet.iInter fun X => ?_
  have hm : Measurable fun θ : State => θ (q X) - θ (p X) - s X :=
    (continuous_apply (q X) |>.sub (continuous_apply (p X)) |>.sub continuous_const).measurable
  exact (measurable_step.comp hm) (measurableSet_singleton 0)

/-- An exact alignment leaves nothing out of alignment. -/
theorem miss_aligned {s : Fin d → ModePhase} (al : Aligned N p q s ψ) : miss N p q s ψ = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => by
    by_contra hne
    exact hθ (al θ fun h0 => hne (by rw [h0, map_zero]))

/-- **THEOREM** (an approximate record). With the weight `ε` out of alignment, every entry of the view is within `2 √ε` of the record. -/
theorem view_near (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (s : Fin d → ModePhase) {ε : ℝ} (hε : 0 < ε) (out : miss N p q s ψ ≤ ε)
    (a b : Fin d → ZMod N) :
    ‖view N p h a b - diagonal (fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ)) a b‖ ≤ 2 * √ε := by
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq, view_diag hp h h1, sub_self, norm_zero]
    positivity
  · rw [diagonal_apply_ne _ hab, sub_zero]
    exact nearly_aligned hp hpq h h1 s hε out hab

/-- **THEOREM** (the exact record is the case `ε = 0`). Nothing out of alignment, almost everywhere, and the view is the record. -/
theorem record_of_miss_zero (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (s : Fin d → ModePhase) (h0 : miss N p q s ψ = 0) :
    view N p h = diagonal fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ) := by
  ext a b
  rw [← sub_eq_zero, ← norm_eq_zero]
  by_contra hne
  set x := ‖view N p h a b - diagonal (fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ)) a b‖
  have hx : 0 < x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have hε : 0 < (x / 4) ^ 2 := by positivity
  have := view_near hp hpq h h1 s hε (by rw [h0]; positivity) a b
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

/-- `aligned_view`, recovered. -/
theorem aligned_view' (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) {s : Fin d → ModePhase} (al : Aligned N p q s ψ) :
    view N p h = diagonal fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ) :=
  record_of_miss_zero hp hpq h h1 s (miss_aligned al)

theorem card_readings : Fintype.card (Fin d → ZMod N) = N ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem view_trace (hp : Injective p) (h : MemLp ψ 2 haar) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    ∑ c, (view N p h c c).re = 1 := by
  simp only [view_diag hp h h1, Complex.ofReal_re]
  exact (weights N p ψ h1).sum_eq_one

/-- The squared entries of the view: the record's, and at most `4 ε` more for each entry. -/
theorem view_purity (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (s : Fin d → ModePhase) {ε : ℝ} (hε : 0 < ε) (out : miss N p q s ψ ≤ ε) :
    ∑ a, ∑ b, ‖view N p h a b‖ ^ 2 ≤ ∑ c, (weights N p ψ h1).prob c ^ 2 + 4 * ε * ((N : ℝ) ^ d) ^ 2 := by
  have each : ∀ a b, ‖view N p h a b‖ ^ 2 ≤ (if a = b then (weights N p ψ h1).prob b ^ 2 else 0) + 4 * ε := fun a b => by
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [view_diag hp h h1, Complex.norm_real, Real.norm_of_nonneg ((weights N p ψ h1).nonneg a)]
      linarith
    · simp only [hab, ↓reduceIte, zero_add]
      have := nearly_aligned hp hpq h h1 s hε out hab
      calc ‖view N p h a b‖ ^ 2 ≤ (2 * √ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = 4 * ε := by rw [mul_pow, Real.sq_sqrt hε.le]; norm_num
  calc _ ≤ ∑ a : Fin d → ZMod N, ∑ b, ((if a = b then (weights N p ψ h1).prob b ^ 2 else 0) + 4 * ε) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => each a b
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        card_readings, nsmul_eq_mul]
      push_cast
      ring

/-- **THEOREM** (the entropy of an approximate record). With the weight `ε` out of alignment, the entropy of the view is at least
`- log (∑ c, P c ^ 2 + 4 ε M ^ 2)`, with `P` the Born weights and `M = N ^ d`, and at most `d log N`. -/
theorem view_entropy (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (s : Fin d → ModePhase) {ε : ℝ} (hε : 0 < ε) (out : miss N p q s ψ ≤ ε) :
    -Real.log (∑ c, (weights N p ψ h1).prob c ^ 2 + 4 * ε * ((N : ℝ) ^ d) ^ 2) ≤
        Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ∧
      Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ≤ d * Real.log N := by
  refine ⟨entropy_purity (Cut.seen_posSemidef (wave N p h)) (view_trace hp h h1) (view_purity hp hpq h h1 s hε out), ?_⟩
  have := entropy_le_log_card (Cut.seen_posSemidef (wave N p h)) (view_trace hp h h1)
  rwa [card_readings, Nat.cast_pow, Real.log_pow] at this

/-- **THEOREM** (near `d log N`). If moreover the Born weights are uniform, the entropy of the view is within `4 ε M ^ 3` of `d log N`,
with `M = N ^ d`. -/
theorem uniform_entropy (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (s : Fin d → ModePhase) {ε : ℝ} (hε : 0 < ε) (out : miss N p q s ψ ≤ ε)
    (uni : ∀ c, (weights N p ψ h1).prob c = 1 / (N : ℝ) ^ d) :
    |Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian - d * Real.log N| ≤ 4 * ε * ((N : ℝ) ^ d) ^ 3 := by
  obtain ⟨lo, hi⟩ := view_entropy hp hpq h h1 s hε out
  set M : ℝ := (N : ℝ) ^ d with hMdef
  have hM : 0 < M := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have sq : ∑ c, (weights N p ψ h1).prob c ^ 2 = 1 / M := by
    simp only [uni, Finset.sum_const, Finset.card_univ, card_readings, nsmul_eq_mul]
    push_cast
    field_simp
    exact hMdef.symm
  rw [sq] at lo
  have e : 1 / M + 4 * ε * M ^ 2 = (1 + 4 * ε * M ^ 3) / M := by field_simp
  rw [e, Real.log_div (by positivity) hM.ne', hMdef, Real.log_pow] at lo
  have l := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * ε * M ^ 3 by positivity)
  rw [abs_le]
  constructor <;> nlinarith [show 0 ≤ 4 * ε * M ^ 3 by positivity]

/-! ## A forward-only state near a full record -/

theorem integral_normSq_Lp (F : Lp ℂ 2 (haar : Measure State)) : ∫ θ, Complex.normSq (F θ) ∂haar = ‖F‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change _ = RCLike.re (inner ℂ (F θ) (F θ))
  rw [inner_self_eq_norm_sq]
  beta_reduce
  rw [Complex.normSq_eq_norm_sq]

theorem integrable_normSq {f : State → ℂ} (h : MemLp f 2 haar) : Integrable (fun θ => Complex.normSq (f θ)) haar := by
  simp_rw [Complex.normSq_eq_norm_sq]
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem normSq_le_split (x y : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.normSq x ≤ (1 + t) * Complex.normSq y + (1 + 1 / t) * Complex.normSq (x - y) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have tri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have s1 : ‖x‖ ^ 2 ≤ (‖y‖ + ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) tri 2
  have s2 : (1 + t) * ‖y‖ ^ 2 + (1 + 1 / t) * ‖x - y‖ ^ 2 - (‖y‖ + ‖x - y‖) ^ 2 = (t * ‖y‖ - ‖x - y‖) ^ 2 / t := by
    field_simp
    ring
  have s3 : 0 ≤ (t * ‖y‖ - ‖x - y‖) ^ 2 / t := by positivity
  linarith

/-- The aligned start: blank holders turned smoothly. -/
def start (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) : State → ℂ := smooth p q (blank N q)

theorem start_weight (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (c : Fin d → ZMod N) :
    ∫ θ in read N p ⁻¹' {c}, Complex.normSq (start N p q θ) ∂haar = 1 / (N : ℝ) ^ d := by
  have w := congrArg (fun P : ProbDist (Fin d → ZMod N) => P.prob c) (weights_smooth hpq (blank_unit (N := N) hq))
  change ∫ θ in read N p ⁻¹' {c}, Complex.normSq (start N p q θ) ∂haar =
    ∫ θ in read N p ⁻¹' {c}, Complex.normSq (blank N q θ) ∂haar at w
  rw [w]
  have hN : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have e : (fun θ => Complex.normSq (blank N q θ)) = (read N q ⁻¹' {0}).indicator fun _ => (N : ℝ) ^ d := by
    funext θ
    by_cases h : θ ∈ read N q ⁻¹' {0}
    · rw [blank, Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.normSq_ofReal, Real.mul_self_sqrt hN.le]
    · rw [blank, Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  rw [e, setIntegral_indicator (measurableSet_read q 0), setIntegral_const, share_both hp hq hpq, smul_eq_mul, pow_add]
  field_simp

/-- **THEOREM** (a forward-only state as near a full record as we like). For every `δ > 0` there is a normalised state of the forward
whole whose view has every entry within `δ` of the record, and entropy within `δ` of `d log N`. -/
theorem forward_record (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : State → ℂ) (h : MemLp ψ 2 haar) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1), h.toLp ∈ forward ∧
      (∀ a b, ‖view N p h a b - diagonal (fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ)) a b‖ ≤ δ) ∧
      d * Real.log N - δ ≤ Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ∧
      Cut.entropy (Cut.seen_posSemidef (wave N p h)).isHermitian ≤ d * Real.log N := by
  set M : ℝ := (N : ℝ) ^ d with hMdef
  have hM : 0 < M := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
  set K : ℝ := 2 + 2 * M + 4 * M ^ 3 with hK
  have hK0 : 0 < K := by positivity
  set η : ℝ := min 1 (δ / K) with hηdef
  have hη : 0 < η := lt_min one_pos (div_pos hδ hK0)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηK : η * K ≤ δ := (le_div_iff₀ hK0).1 (min_le_right _ _)
  -- the aligned start, raised into the forward whole
  have hs : MemLp (start N p q) 2 haar := memLp_smooth hpq memLp_blank
  obtain ⟨m, -, P, hP, hd⟩ := forward_near hs (half_pos hη)
  set φ : State → ℂ := raised m (start N p q) with hφ
  have hφm : MemLp φ 2 haar := memLp_raised m hs
  set Φ : Lp ℂ 2 haar := hφm.toLp with hΦ
  have nφ : ∀ θ, Complex.normSq (φ θ) = Complex.normSq (start N p q θ) := normSq_raised m _
  have hΦ1 : ‖Φ‖ = 1 := by
    have e := integral_normSq_Lp Φ
    have su : ∫ θ, Complex.normSq (start N p q θ) ∂haar = 1 := smooth_unit hpq (blank_unit (N := N) hq)
    rw [integral_congr_ae (hφm.coeFn_toLp.mono fun θ hθ => by rw [hθ]), funext nφ, su] at e
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e.symm)
  -- normalise
  have hPΦ : |‖P‖ - 1| ≤ ‖P - Φ‖ := by rw [← hΦ1]; exact abs_norm_sub_norm_le P Φ
  have hP0 : 0 < ‖P‖ := by
    have := (abs_le.1 hPΦ).1
    linarith
  set P' : Lp ℂ 2 haar := ((‖P‖⁻¹ : ℝ) : ℂ) • P with hP'
  have nP' : ‖P'‖ = 1 := by
    rw [hP', norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hP0.le), inv_mul_cancel₀ hP0.ne']
  have dP' : ‖P' - P‖ ≤ ‖P - Φ‖ := by
    have e : P' - P = ((‖P‖⁻¹ - 1 : ℝ) : ℂ) • P := by
      rw [hP', Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hP0, ← abs_mul, abs_of_pos hP0,
      sub_mul, inv_mul_cancel₀ hP0.ne', one_mul, abs_sub_comm]
    exact hPΦ
  have hr : ‖P' - Φ‖ ≤ η := by
    calc ‖P' - Φ‖ = ‖(P' - P) + (P - Φ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖P' - P‖ + ‖P - Φ‖ := norm_add_le _ _
      _ ≤ η := by linarith
  -- the state
  set ψ : State → ℂ := ⇑P' with hψ
  have h : MemLp ψ 2 haar := Lp.memLp P'
  have h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1 := by rw [integral_normSq_Lp, nP', one_pow]
  have hfw : h.toLp ∈ forward := by
    rw [Lp.toLp_coeFn]
    exact forward.smul_mem _ hP
  -- the difference from the raised start
  have hdiff : MemLp (fun θ => ψ θ - φ θ) 2 haar := h.sub hφm
  have idiff : ∫ θ, Complex.normSq (ψ θ - φ θ) ∂haar ≤ η ^ 2 := by
    have e : ∫ θ, Complex.normSq (ψ θ - φ θ) ∂haar = ‖P' - Φ‖ ^ 2 := by
      rw [← integral_normSq_Lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub P' Φ, hφm.coeFn_toLp] with θ h2 h3
      rw [h2, Pi.sub_apply, h3]
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  have intd := integrable_normSq hdiff
  have nn : ∀ θ, 0 ≤ Complex.normSq (ψ θ - φ θ) := fun θ => Complex.normSq_nonneg _
  -- little out of alignment
  have al : Aligned N p q 0 (start N p q) := cwrite_aligned hq blank_ready
  have out : miss N p q 0 ψ ≤ η ^ 2 := by
    have e : miss N p q 0 ψ = ∫ θ in (window N p q 0)ᶜ, Complex.normSq (ψ θ - φ θ) ∂haar := by
      refine setIntegral_congr_fun (measurableSet_window p q 0).compl fun θ hθ => ?_
      have : φ θ = 0 := by
        by_contra hne
        have hs0 : start N p q θ ≠ 0 := fun h0 => hne (by rw [hφ, raised, h0, mul_zero])
        exact hθ (al θ hs0)
      simp only [this, sub_zero]
    rw [e]
    exact (setIntegral_le_integral intd (.of_forall nn)).trans idiff
  have hε : 0 < η ^ 2 := by positivity
  -- the weights are near uniform
  have wle : ∀ c, (weights N p ψ h1).prob c ≤ (1 + η) / M + η + η ^ 2 := fun c => by
    change ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar ≤ _
    have i1 : IntegrableOn (fun θ => (1 + η) * Complex.normSq (φ θ)) (read N p ⁻¹' {c}) haar :=
      ((integrable_normSq hφm).const_mul _).integrableOn
    have i2 : IntegrableOn (fun θ => (1 + 1 / η) * Complex.normSq (ψ θ - φ θ)) (read N p ⁻¹' {c}) haar :=
      (intd.const_mul _).integrableOn
    calc _ ≤ ∫ θ in read N p ⁻¹' {c}, ((1 + η) * Complex.normSq (φ θ) + (1 + 1 / η) * Complex.normSq (ψ θ - φ θ)) ∂haar :=
          setIntegral_mono (integrable_normSq h).integrableOn (i1.add i2) fun θ => normSq_le_split _ _ hη
      _ = (1 + η) * (1 / M) + (1 + 1 / η) * ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ - φ θ) ∂haar := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul, funext nφ, start_weight hp hq hpq]
      _ ≤ (1 + η) * (1 / M) + (1 + 1 / η) * η ^ 2 := by
          gcongr
          exact (setIntegral_le_integral intd (.of_forall nn)).trans idiff
      _ = (1 + η) / M + η + η ^ 2 := by field_simp; ring
  have sq : ∑ c, (weights N p ψ h1).prob c ^ 2 ≤ (1 + η) / M + η + η ^ 2 := by
    calc _ ≤ ∑ c, (weights N p ψ h1).prob c * ((1 + η) / M + η + η ^ 2) :=
          Finset.sum_le_sum fun c _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (wle c) ((weights N p ψ h1).nonneg c)
      _ = _ := by rw [← Finset.sum_mul, (weights N p ψ h1).sum_eq_one, one_mul]
  obtain ⟨lo, hi⟩ := view_entropy hp hpq h h1 0 hε out
  refine ⟨ψ, h, h1, hfw, fun a b => ?_, ?_, hi⟩
  · have := view_near hp hpq h h1 0 hε out a b
    rw [Real.sqrt_sq hη.le] at this
    have h2 : 2 * η ≤ η * K := by
      rw [hK]
      nlinarith [pow_pos hM 3]
    linarith
  · -- the entropy is near `d log N`
    set X : ℝ := η + M * η + M * η ^ 2 + 4 * η ^ 2 * M ^ 3 with hX
    have hX0 : 0 ≤ X := by positivity
    have hXδ : X ≤ δ := by
      have : X ≤ η * K := by
        have h2 : η ^ 2 ≤ η := by nlinarith
        rw [hK, hX]
        nlinarith [mul_le_mul_of_nonneg_left h2 hM.le, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * M ^ 3 by positivity)]
      linarith
    have hY : (1 + η) / M + η + η ^ 2 + 4 * η ^ 2 * M ^ 2 = (1 + X) / M := by
      rw [hX]
      field_simp
      ring
    have mono : Real.log (∑ c, (weights N p ψ h1).prob c ^ 2 + 4 * η ^ 2 * M ^ 2) ≤ Real.log ((1 + X) / M) := by
      rw [← hY]
      refine Real.log_le_log ?_ (by linarith)
      have : 0 < 4 * η ^ 2 * M ^ 2 := by positivity
      have : 0 ≤ ∑ c, (weights N p ψ h1).prob c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
      linarith
    rw [Real.log_div (by positivity) hM.ne', hMdef, Real.log_pow] at mono
    have l := Real.log_le_sub_one_of_pos (show 0 < 1 + X by positivity)
    linarith

end

end DimensionalUnification.ApproxRecord

#print axioms DimensionalUnification.ApproxRecord.entropy_purity
#print axioms DimensionalUnification.ApproxRecord.entropy_le_log_card
#print axioms DimensionalUnification.ApproxRecord.view_near
#print axioms DimensionalUnification.ApproxRecord.record_of_miss_zero
#print axioms DimensionalUnification.ApproxRecord.aligned_view'
#print axioms DimensionalUnification.ApproxRecord.view_entropy
#print axioms DimensionalUnification.ApproxRecord.uniform_entropy
#print axioms DimensionalUnification.ApproxRecord.forward_record
