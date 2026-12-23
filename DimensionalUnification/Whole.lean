import Mathlib

/-!
# 1. The whole, and why records do not translate

The whole is one reversible evolution of infinitely many oscillators, one for each prime. At `t` the mode `p` has the phase `t log p`.
The parameter `t` only orders the evolution. There is no clock here, no position and no metric.

A **record** is not a second system. It is the whole read at a few of its modes, each to one of `N` steps of a turn (`read`).

* `only_haar`: exactly one probability measure on the states of the whole is invariant under its evolution (unique ergodicity).
* `evolution_dense`: so the orbit is dense in the combinations of phases (Kronecker). The reason is that whole numbers
  factorise in one way only: no combination of the frequencies `log p` cancels (`frequency_ne_zero`).
* `never_translates`: **two records that see different modes do not translate into each other, by any rule.**
* `join_needs`: **their join is bigger than either.** What produces both has at least `N ^ (d + e)` states. For two three-dimensional
  records that is `N ^ 6`, and as records see more modes there is no limit. So what joins them is high-dimensional.
-/

namespace DimensionalUnification

open MeasureTheory Set Function Filter
open scoped BoundedContinuousFunction ComplexConjugate Topology

noncomputable section

/-- The phase of one mode. -/
abbrev Phase := AddCircle (2 * Real.pi)

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- A state of the whole: a phase for every prime. -/
abbrev State := Nat.Primes → Phase

/-- **The evolution of the whole.** -/
def evolution : ℝ →+ State where
  toFun t p := ((t * Real.log p.val : ℝ) : Phase)
  map_zero' := by ext p; simp
  map_add' a b := by ext p; simp [add_mul]

/-! ## The orbit is dense -/

/-- The frequency of a combination of modes. -/
def frequency (k : Nat.Primes →₀ ℤ) : ℝ := k.sum fun p z => z * Real.log p.val

/-- No combination of modes has frequency zero: whole numbers factorise in one way only. -/
theorem frequency_ne_zero {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) : frequency k ≠ 0 := fun h => by
  have ne : ∀ p : Nat.Primes, ((p.val : ℚ)) ≠ 0 := fun p => Nat.cast_ne_zero.2 p.2.ne_zero
  have pos : 0 < ∏ p ∈ k.support, ((p.val : ℚ)) ^ k p :=
    Finset.prod_pos fun p _ => zpow_pos (Nat.cast_pos.2 p.2.pos) _
  have one : ∏ p ∈ k.support, ((p.val : ℚ)) ^ k p = 1 := by
    have e : Real.log ((∏ p ∈ k.support, ((p.val : ℚ)) ^ k p : ℚ) : ℝ) = 0 := by
      push_cast
      rw [Real.log_prod fun p _ => zpow_ne_zero _ (Nat.cast_ne_zero.2 p.2.ne_zero), ← h]
      exact Finset.sum_congr rfl fun p _ => Real.log_zpow _ _
    exact_mod_cast Real.eq_one_of_pos_of_log_eq_zero (by exact_mod_cast pos) e
  refine hk (Finsupp.ext fun q => ?_)
  have : Fact q.val.Prime := ⟨q.2⟩
  have v : ∀ s : Finset Nat.Primes, padicValRat q (∏ p ∈ s, ((p.val : ℚ)) ^ k p) = ∑ p ∈ s, if p = q then k p else 0 := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons p s hp ih =>
      rw [Finset.prod_cons, Finset.sum_cons, padicValRat.mul (zpow_ne_zero _ (ne p))
        (Finset.prod_ne_zero_iff.2 fun r _ => zpow_ne_zero _ (ne r)), ih, padicValRat.zpow]
      by_cases hpq : p = q
      · subst hpq; simp [padicValRat.self p.2.one_lt]
      · have : ¬ q.val ∣ p.val := fun h => hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 h).symm)
        simp [hpq, this]
  have := v k.support
  rw [one, padicValRat.one, Finset.sum_ite_eq'] at this
  by_contra hq
  rw [ite_eq_left (Finsupp.mem_support_iff.2 hq)] at this
  exact hq this.symm

/-- A character of the torus of phases, with the winding number `k p` in each mode `p`. -/
def wave (k : Nat.Primes →₀ ℤ) : State →ᵇ ℂ := .mkOfCompact
  { toFun := fun θ => k.prod fun p z => ((θ p).toCircle : ℂ) ^ z
    continuous_toFun := continuous_finsetProd _ fun p _ => (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_apply p))).zpow₀ _ fun _ => .inl (Circle.coe_ne_zero _) }

theorem wave_apply (k : Nat.Primes →₀ ℤ) (θ : State) : wave k θ = k.prod fun p z => ((θ p).toCircle : ℂ) ^ z := rfl

theorem wave_add (k : Nat.Primes →₀ ℤ) (x y : State) : wave k (x + y) = wave k x * wave k y := by
  simp [wave_apply, Finsupp.prod, AddCircle.toCircle_add, mul_zpow, Finset.prod_mul_distrib]

theorem wave_evolution (k : Nat.Primes →₀ ℤ) (t : ℝ) : wave k (evolution t) = Complex.exp (frequency k * t * Complex.I) := by
  change ∏ p ∈ k.support, _ ^ k p = _
  simp_rw [evolution, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne',
    one_mul, ← Complex.exp_int_mul, ← Complex.exp_sum, frequency, Finsupp.sum]
  push_cast
  simp_rw [Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

/-- Under an invariant measure, every character but the constant one averages to zero. -/
theorem integral_wave {μ : Measure State} [IsProbabilityMeasure μ] (h : ∀ t, MeasurePreserving (evolution t + ·) μ μ)
    (k : Nat.Primes →₀ ℤ) : ∫ θ, wave k θ ∂μ = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk, wave_apply]
  · have e := (h (Real.pi / frequency k)).integral_comp (measurableEmbedding_addLeft _) (wave k)
    simp_rw [wave_add, integral_const_mul, wave_evolution] at e
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (frequency_ne_zero hk), Complex.exp_pi_mul_I] at e
    linear_combination -(1 / 2 : ℂ) * e

/-- Haar measure on the states: the uniform one. -/
def haar : Measure State := .addHaarMeasure ⊤

instance : IsProbabilityMeasure haar := ⟨Measure.addHaarMeasure_self⟩
instance : haar.IsAddHaarMeasure := inferInstanceAs (Measure.IsAddHaarMeasure (.addHaarMeasure _))

/-- **THEOREM.** (unique ergodicity). Haar measure is the only invariant probability measure. -/
theorem only_haar {μ : Measure State} [IsProbabilityMeasure μ] (h : ∀ t, MeasurePreserving (evolution t + ·) μ μ) : μ = haar := by
  have star_wave : ∀ k, star (wave k) = wave (-k) := fun k => by
    ext θ
    simp only [BoundedContinuousFunction.star_apply, wave_apply, Finsupp.prod, Finsupp.support_neg, Finsupp.coe_neg, Pi.neg_apply,
      star_prod, star_zpow₀, zpow_neg]
    exact Finset.prod_congr rfl fun p _ => by
      rw [← inv_zpow, Complex.inv_eq_conj (Circle.norm_coe _)]; rfl
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℂ) (A := StarAlgebra.adjoin ℂ (range wave)) ?_ fun g hg' => ?_
  · intro x y hxy
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hxy
    refine ⟨_, ⟨_, ⟨wave (.single p 1), StarAlgebra.subset_adjoin _ _ ⟨_, rfl⟩, rfl⟩, rfl⟩, fun e => hp ?_⟩
    refine AddCircle.injective_toCircle Real.two_pi_pos.ne' (Circle.coe_inj.1 ?_)
    simpa [wave_apply] using e
  · have hg : g ∈ Submodule.span ℂ (range wave) := by
      have := (StarAlgebra.adjoin_eq_span (R := ℂ) (range wave)).le hg'
      refine Submodule.span_mono (fun f hf => ?_) this
      refine Submonoid.closure_induction ?_ ⟨0, by ext; simp [wave_apply]⟩ ?_ hf
      · rintro _ (h | ⟨k, h⟩)
        · exact h
        · exact ⟨-k, by rw [← star_wave, h, star_star]⟩
      · rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
        exact ⟨k + l, by ext θ; exact Finsupp.prod_add_index' (by simp) fun p a b => zpow_add₀ (Circle.coe_ne_zero _) a b⟩
    clear hg'
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      rw [integral_wave h, integral_wave fun t => measurePreserving_add_left haar _]
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable _) (g.integrable _), integral_add (f.integrable _) (g.integrable _), hf, hg]
    | smul c f _ hf => simp only [FunLike.coe_smul, Pi.smul_apply, integral_smul, hf]

/-- **THEOREM** (Kronecker). The orbit is dense in the states of the whole. -/
theorem evolution_dense : DenseRange evolution := by
  let H := evolution.range.topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.1 evolution.range.isClosed_topologicalClosure.isCompact
  let ν : Measure H := .addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  have m : Measurable ((↑) : H → State) := measurable_subtype_coe
  have e : ν.map ((↑) : H → State) = haar := only_haar fun t => by
    let g : H := ⟨evolution t, subset_closure ⟨t, rfl⟩⟩
    refine ⟨measurable_const_add _, ?_⟩
    rw [Measure.map_map (measurable_const_add _) m]
    conv_rhs => rw [← map_add_left_eq_self ν g, Measure.map_map m (measurable_const_add _)]
    rfl
  have closed := evolution.range.isClosed_topologicalClosure
  refine dense_iff_closure_eq.2 (closed.measure_eq_one_iff_eq_univ (μ := haar).1 ?_)
  rw [← e, Measure.map_apply m closed.measurableSet]
  exact (congrArg ν (Subtype.coe_preimage_self _)).trans measure_univ

/-! ## Reading the whole -/

/-- Which of the `N` steps of a turn a phase is in. -/
def step (N : ℕ) [NeZero N] : Phase → ZMod N :=
  Periodic.lift (f := fun x : ℝ => ((⌊x * N / (2 * Real.pi)⌋ : ℤ) : ZMod N)) fun x => by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have e : (x + 2 * Real.pi) * N / (2 * Real.pi) = x * N / (2 * Real.pi) + (N : ℤ) := by push_cast; field_simp
    simp [e]

variable {N d e : ℕ} [NeZero N]

theorem step_coe (x : ℝ) : step N (x : Phase) = ((⌊x * N / (2 * Real.pi)⌋ : ℤ) : ZMod N) := rfl

/-- What a record of the modes `p` reads of a state of the whole. -/
def read (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (θ : State) : Fin d → ZMod N := fun X => step N (θ (p X))

/-- Every reading of different modes occurs along the evolution. -/
theorem every_reading {p : Fin d → Nat.Primes} (hp : Injective p) (c : Fin d → ZMod N) : ∃ t, read N p (evolution t) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  let mid (k : ZMod N) : ℝ := (k.val + 1 / 2) * (2 * Real.pi) / N
  have near : ∀ k : ZMod N, ∀ᶠ θ in 𝓝 (mid k : Phase), step N θ = k := fun k => by
    have e : mid k * N / (2 * Real.pi) = k.val + 1 / 2 := by unfold mid; field_simp
    have c : Continuous fun x : ℝ => x * N / (2 * Real.pi) := by fun_prop
    rw [QuotientAddGroup.nhds_eq, eventually_map]
    filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds (a := (k.val : ℝ)) (b := k.val + 1) (by linarith) (by linarith))] with x hx
    rw [step_coe, Int.floor_eq_iff (z := (k.val : ℤ)) |>.2 ⟨by exact_mod_cast hx.1.le, by exact_mod_cast hx.2⟩]
    simp
  obtain ⟨_, h, t, rfl⟩ := mem_closure_iff_nhds.1 (evolution_dense (extend p (fun X => (mid (c X) : Phase)) 0)) _ <|
    eventually_all.2 fun X => (continuous_apply (A := fun _ : Nat.Primes => Phase) (p X)).continuousAt.eventually <| by
      simpa only [hp.extend_apply] using near (c X)
  exact ⟨t, funext h⟩

variable {p : Fin d → Nat.Primes} {q : Fin e → Nat.Primes}

/-- For two records with no mode in common, every pair of readings occurs. -/
theorem every_pair (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (a : Fin d → ZMod N) (b : Fin e → ZMod N) :
    ∃ t, read N p (evolution t) = a ∧ read N q (evolution t) = b := by
  obtain ⟨t, h⟩ := every_reading (N := N) (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩) (Fin.append a b)
  exact ⟨t, funext fun X => by simpa [read] using congrFun h (Fin.castAdd e X),
    funext fun Y => by simpa [read] using congrFun h (Fin.natAdd d Y)⟩

/-- **THEOREM** (records do not translate). No rule gives one record from another that sees different modes. -/
theorem never_translates (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (he : 0 < e) (hN : 2 ≤ N) :
    ¬ ∃ rule : (Fin d → ZMod N) → (Fin e → ZMod N), ∀ t, rule (read N p (evolution t)) = read N q (evolution t) := by
  rintro ⟨rule, h⟩
  have : Fact (1 < N) := ⟨hN⟩
  obtain ⟨t, h1, h2⟩ := every_pair (N := N) hp hq hpq 0 0
  obtain ⟨u, h3, h4⟩ := every_pair (N := N) hp hq hpq 0 1
  have := (h t).symm.trans ((congrArg rule (h1.trans h3.symm)).trans (h u))
  rw [h2, h4] at this
  exact zero_ne_one (congrFun this ⟨0, he⟩)

/-- **THEOREM** (the join is bigger). Whatever produces two records of different modes has at least `N ^ (d + e)` states. -/
theorem join_needs {S : Type*} [Fintype S] (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y)
    (f : S → Fin d → ZMod N) (g : S → Fin e → ZMod N) (h : ∀ t, ∃ s, f s = read N p (evolution t) ∧ g s = read N q (evolution t)) :
    N ^ (d + e) ≤ Fintype.card S := by
  have hs : Surjective fun s => (f s, g s) := fun ⟨a, b⟩ => by
    obtain ⟨t, h1, h2⟩ := every_pair hp hq hpq a b
    obtain ⟨s, h3, h4⟩ := h t
    exact ⟨s, Prod.ext (h3.trans h1) (h4.trans h2)⟩
  simpa [ZMod.card, pow_add] using Fintype.card_le_of_surjective _ hs

end

end DimensionalUnification

#print axioms DimensionalUnification.only_haar
#print axioms DimensionalUnification.evolution_dense
#print axioms DimensionalUnification.never_translates
#print axioms DimensionalUnification.join_needs
