import DimensionalUnification.Hangs.RecordIsAlignment

/-!
# With energy never negative, the primes are the parts, and no record is perfect

`RecordIsAlignment` leaves open what picks the modes that count as separate parts. `Levels` takes the whole's states to wind forwards only:
its levels are the whole numbers `n`, with energy `log n`, which is never negative. This file follows that up.

**The parts.** `parts_are_primes`: a relabelling of the levels that keeps products, and can be taken back, takes each prime to a prime. So
the primes are the parts, whichever way the levels are labelled. The smooth turn of `RecordIsAlignment` takes `q` to `p q`, which is not a
prime (`composite_not_part`). So it is no such relabelling: to take it back `q` would have to go to `q / p`.

**No perfect record.** `MakingARecord` starts from a holder that is exactly ready. That and never-negative energy exclude each other.
* `product_coef`, `no_zero_product`: two states of the forward whole whose product is zero everywhere are not both nonzero. The reason is
  that lowest energies add. If `a` is the lowest level in one and `b` the lowest in the other, the product has the level `a b`.
* `never_ready`, `never_aligned`: so no state of the forward whole is exactly ready, or exactly aligned. Such a state and the same state
  with its holders turned by one step would have product zero. (For one mode this is a case of a theorem of F. and M. Riesz.)

**But as near as we like.** `forward_near`: any state at all is within `ε` of a state of the forward whole, once its levels are all raised by
one factor `m`. That costs the energy `log m` and does not change where the state is zero, so it stays ready (`ready_raised`).
* `nearly_aligned`: if at most the weight `ε` is out of alignment, no interference between two steps is larger than `2 √ε`.

So the results of `MakingARecord`, `RecordLasts` and `RecordIsAlignment` about exactly ready or aligned states are about a limit that the
forward whole comes near and does not reach. A record of it is never perfect.

**Taken.** That the whole's states wind forwards only, as in `Levels`, and that waves multiply, so a relabelling has to keep products. A
division into parts that does not keep products is not ruled out here. **Not shown.** How much energy a given nearness costs.
-/

namespace DimensionalUnification.ForwardOnly

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open DimensionalUnification.MakingARecord DimensionalUnification.RecordIsAlignment DimensionalUnification.Levels
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## The parts -/

/-- **THEOREM** (the parts are the primes). -/
theorem parts_are_primes (f : ℕ ≃* ℕ) {p : ℕ} (hp : p.Prime) : (f p).Prime :=
  (Nat.irreducible_iff_nat_prime _).1 ((MulEquiv.irreducible_iff f).2 hp)

/-- The composite mode is not a part. -/
theorem composite_not_part (p q : Nat.Primes) (f : ℕ ≃* ℕ) : f q ≠ p * q := fun h =>
  Nat.not_prime_mul p.2.one_lt.ne' q.2.one_lt.ne' (h ▸ parts_are_primes f q.2)

/-! ## The forward whole -/

theorem memLp_level (n : ℕ) : MemLp (level n) 2 haar := (level n).continuous.memLp_top_of_hasCompactSupport
  (HasCompactSupport.of_compactSpace _) haar |>.mono_exponent le_top

/-- The level `n` as a state. -/
def lev (n : ℕ) : Lp ℂ 2 haar := (memLp_level n).toLp

/-- **The forward whole**: the states made of levels with whole numbers, and their limits. -/
def forward : Submodule ℂ (Lp ℂ 2 haar) := (Submodule.span ℂ (lev '' {n | n ≠ 0})).topologicalClosure

/-- How much of the level `n` there is in a state. -/
def coef (n : ℕ) : Lp ℂ 2 haar →L[ℂ] ℂ := innerSL ℂ (lev n)

theorem coef_lev {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : coef m (lev n) = if m = n then 1 else 0 := by
  change ⟪lev m, lev n⟫_ℂ = _
  rw [L2.inner_def, ← ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl), ← level_orthonormal hn hm]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_level m).coeFn_toLp, (memLp_level n).coeFn_toLp] with θ h1 h2
  change ⟪(memLp_level m).toLp _ θ, (memLp_level n).toLp _ θ⟫_ℂ = _
  rw [h1, h2]
  simp

/-- A state of the forward whole with none of the levels is zero. -/
theorem eq_zero_of_coef {F : Lp ℂ 2 haar} (hF : F ∈ forward) (h : ∀ n ≠ 0, coef n F = 0) : F = 0 := by
  have e : Set.EqOn (innerSL ℂ F) (0 : Lp ℂ 2 haar →L[ℂ] ℂ) (closure (Submodule.span ℂ (lev '' {n | n ≠ 0}))) := by
    refine ContinuousLinearMap.eqOn_closure_span ?_
    rintro _ ⟨n, hn, rfl⟩
    change ⟪F, lev n⟫_ℂ = 0
    rw [← inner_conj_symm, show ⟪lev n, F⟫_ℂ = 0 from h n hn, map_zero]
  exact inner_self_eq_zero.1 (e hF)

theorem memLp_twist (F : Lp ℂ 2 haar) (n : ℕ) : MemLp (fun θ => conj (F θ) * level n θ) 2 haar := by
  refine (Lp.memLp F).of_le ((Lp.aestronglyMeasurable F).star.mul (level n).continuous.aestronglyMeasurable) (.of_forall fun θ => ?_)
  have : ‖level n θ‖ = 1 := by
    have h := level_norm n θ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
  rw [norm_mul, this, mul_one, RCLike.norm_conj]

/-- How much of the level `n` there is in the product of two states. -/
def prodCoef (n : ℕ) (F : Lp ℂ 2 haar) : Lp ℂ 2 haar →L[ℂ] ℂ := innerSL ℂ (memLp_twist F n).toLp

theorem prodCoef_eq (n : ℕ) (F G : Lp ℂ 2 haar) : prodCoef n F G = ∫ θ, F θ * G θ * conj (level n θ) ∂haar := by
  change ⟪(memLp_twist F n).toLp, G⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_twist F n).coeFn_toLp] with θ h
  change ⟪(memLp_twist F n).toLp _ θ, G θ⟫_ℂ = _
  rw [h]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

theorem prodCoef_symm (n : ℕ) (F G : Lp ℂ 2 haar) : prodCoef n F G = prodCoef n G F := by
  rw [prodCoef_eq, prodCoef_eq]
  simp only [mul_comm (F _)]

theorem prodCoef_lev {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) :
    prodCoef n (lev a) (lev b) = if a * b = n then 1 else 0 := by
  rw [prodCoef_eq, ← level_orthonormal (mul_ne_zero ha hb) hn]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_level a).coeFn_toLp, (memLp_level b).coeFn_toLp] with θ h1 h2
  change (memLp_level a).toLp _ θ * (memLp_level b).toLp _ θ * _ = _
  rw [h1, h2, level_mul ha hb]

/-- **THEOREM** (levels multiply, and so energies add). -/
theorem product_coef {F G : Lp ℂ 2 haar} (hF : F ∈ forward) (hG : G ∈ forward) {n : ℕ} (hn : n ≠ 0) :
    prodCoef n F G = ∑ x ∈ n.divisorsAntidiagonal, coef x.1 F * coef x.2 G := by
  have pos : ∀ x ∈ n.divisorsAntidiagonal, x.1 ≠ 0 ∧ x.2 ≠ 0 := fun x hx =>
    mul_ne_zero_iff.1 ((Nat.mem_divisorsAntidiagonal.1 hx).1 ▸ hn)
  have one : ∀ {a : ℕ}, a ≠ 0 → ∀ {G : Lp ℂ 2 haar}, G ∈ forward →
      prodCoef n (lev a) G = ∑ x ∈ n.divisorsAntidiagonal, coef x.1 (lev a) * coef x.2 G := fun {a} ha {G} hG => by
    have e : Set.EqOn (prodCoef n (lev a)) (∑ x ∈ n.divisorsAntidiagonal, coef x.1 (lev a) • coef x.2 : Lp ℂ 2 haar →L[ℂ] ℂ)
        (closure (Submodule.span ℂ (lev '' {n | n ≠ 0}))) := by
      refine ContinuousLinearMap.eqOn_closure_span ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [prodCoef_lev ha hb hn, _root_.sum_apply]
      simp only [_root_.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun x hx => by rw [coef_lev (pos x hx).1 ha, coef_lev (pos x hx).2 hb]]
      by_cases h : a * b = n
      · rw [ite_eq_left h, Finset.sum_eq_single (a, b)]
        · simp
        · intro x _ hx
          by_cases h1 : x.1 = a
          · have h2 : x.2 ≠ b := fun h2 => hx (Prod.ext h1 h2)
            simp [h2]
          · simp [h1]
        · exact fun hx => absurd (Nat.mem_divisorsAntidiagonal.2 ⟨h, hn⟩) hx
      · rw [ite_eq_right h, Finset.sum_eq_zero]
        intro x hx
        by_cases h1 : x.1 = a
        · have h2 : x.2 ≠ b := fun h2 => h (by rw [← h1, ← h2]; exact (Nat.mem_divisorsAntidiagonal.1 hx).1)
          simp [h2]
        · simp [h1]
    have := e hG
    rwa [_root_.sum_apply] at this
  have e : Set.EqOn (prodCoef n G) (∑ x ∈ n.divisorsAntidiagonal, coef x.2 G • coef x.1 : Lp ℂ 2 haar →L[ℂ] ℂ)
      (closure (Submodule.span ℂ (lev '' {n | n ≠ 0}))) := by
    refine ContinuousLinearMap.eqOn_closure_span ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [prodCoef_symm, one ha hG, _root_.sum_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have := e hF
  rw [_root_.sum_apply] at this
  rw [prodCoef_symm, this]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **THEOREM** (lowest energies add). Two states of the forward whole whose product is zero are not both nonzero. -/
theorem no_zero_product {F G : Lp ℂ 2 haar} (hF : F ∈ forward) (hG : G ∈ forward) (h : ∀ᵐ θ ∂haar, F θ * G θ = 0) :
    F = 0 ∨ G = 0 := by
  classical
  by_contra! hne
  have low : ∀ {F : Lp ℂ 2 haar}, F ∈ forward → F ≠ 0 → ∃ a, (a ≠ 0 ∧ coef a F ≠ 0) ∧ ∀ m < a, m ≠ 0 → coef m F = 0 :=
    fun {F} hF h0 => by
      have ex : ∃ a, a ≠ 0 ∧ coef a F ≠ 0 := by
        by_contra! h
        exact h0 (eq_zero_of_coef hF h)
      exact ⟨Nat.find ex, Nat.find_spec ex, fun m hm h1 => by_contra fun h2 => Nat.find_min ex hm ⟨h1, h2⟩⟩
  obtain ⟨a, ⟨ha, hFa⟩, hFlow⟩ := low hF hne.1
  obtain ⟨b, ⟨hb, hGb⟩, hGlow⟩ := low hG hne.2
  have hab := mul_ne_zero ha hb
  have h0 : prodCoef (a * b) F G = 0 := by
    rw [prodCoef_eq, integral_eq_zero_of_ae]
    filter_upwards [h] with θ hθ
    rw [hθ, zero_mul, Pi.zero_apply]
  rw [product_coef hF hG hab, Finset.sum_eq_single (a, b)] at h0
  · exact mul_ne_zero hFa hGb h0
  · intro x hx hxne
    obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (hx1 ▸ hab)
    rcases lt_trichotomy x.1 a with hlt | heq | hgt
    · rw [hFlow _ hlt h1, zero_mul]
    · exact absurd (Prod.ext heq (Nat.eq_of_mul_eq_mul_left ha.bot_lt (heq ▸ hx1))) hxne
    · have : x.2 < b := by
        by_contra! hle
        exact absurd hx1 (Nat.mul_lt_mul_of_lt_of_le hgt hle h2.bot_lt).ne'
      rw [hGlow _ this h2, mul_zero]
  · exact fun hx => absurd (Nat.mem_divisorsAntidiagonal.2 ⟨rfl, hab⟩) hx

/-- Every phase turned by a fixed amount. -/
def turned (u : State) : Lp ℂ 2 haar →ₗᵢ[ℂ] Lp ℂ 2 haar :=
  Lp.compMeasurePreservingₗᵢ ℂ (u + ·) (measurePreserving_add_left haar u)

theorem turned_toLp (u : State) {ψ : State → ℂ} (h : MemLp ψ 2 haar) :
    turned u h.toLp = (h.comp_measurePreserving (measurePreserving_add_left haar u)).toLp :=
  Lp.toLp_compMeasurePreserving h _

/-- A turn keeps the forward whole. -/
theorem turned_forward (u : State) {F : Lp ℂ 2 haar} (hF : F ∈ forward) : turned u F ∈ forward := by
  have h : forward ≤ forward.comap (turned u).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (turned u).continuous)
    rintro _ ⟨n, hn, rfl⟩
    have e : turned u (lev n) = level n u • lev n := by
      rw [lev, turned_toLp, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (.of_forall fun θ => level_add n u θ)
    change turned u (lev n) ∈ forward
    rw [e]
    exact forward.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, hn, rfl⟩))
  exact h hF

/-- A state of the forward whole that is never nonzero together with its turn by `u` is zero. -/
theorem zero_of_turn {ψ : State → ℂ} (h : MemLp ψ 2 haar) (hf : h.toLp ∈ forward) (u : State)
    (h0 : ∀ θ, ψ θ * ψ (u + θ) = 0) : ψ =ᵐ[haar] 0 := by
  have hp : ∀ᵐ θ ∂haar, (h.toLp : Lp ℂ 2 haar) θ * (turned u h.toLp : Lp ℂ 2 haar) θ = 0 := by
    rw [turned_toLp]
    filter_upwards [h.coeFn_toLp, (h.comp_measurePreserving (measurePreserving_add_left haar u)).coeFn_toLp] with θ h1 h2
    rw [h1, h2]
    exact h0 θ
  have hz : (h.toLp : Lp ℂ 2 haar) = 0 := by
    rcases no_zero_product hf (turned_forward u hf) hp with h1 | h1
    · exact h1
    · rw [← norm_eq_zero, ← (turned u).norm_map, h1, norm_zero]
  exact (MemLp.toLp_eq_toLp_iff h MemLp.zero).1 (hz.trans (MemLp.toLp_zero _).symm)

variable {d N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes} {ψ : State → ℂ}

/-- **THEOREM** (never exactly ready). -/
theorem never_ready (hq : Injective q) (hN : 2 ≤ N) (hd : 0 < d) (h : MemLp ψ 2 haar) (hf : h.toLp ∈ forward) (r : Ready N q ψ) :
    ψ =ᵐ[haar] 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  refine zero_of_turn h hf (shift N q fun _ => 1) fun θ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have e1 : read N q θ = 0 := by_contra fun h' => h1 (r _ h')
  have e2 : read N q (shift N q (fun _ => 1) + θ) = 0 := by_contra fun h' => h2 (r _ h')
  rw [read_shift hq, e1, add_zero] at e2
  exact one_ne_zero (congrFun e2 ⟨0, hd⟩)

/-- **THEOREM** (never exactly aligned). -/
theorem never_aligned (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (hN : 2 ≤ N) (hd : 0 < d) (h : MemLp ψ 2 haar)
    (hf : h.toLp ∈ forward) {s : Fin d → ModePhase} (al : Aligned N p q s ψ) : ψ =ᵐ[haar] 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  refine zero_of_turn h hf (shift N q fun _ => 1) fun θ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have e1 := al _ h1 ⟨0, hd⟩
  have e2 := al _ h2 ⟨0, hd⟩
  have hq1 : shift N q (fun _ => 1) (q ⟨0, hd⟩) = turn 1 := hq.extend_apply _ _ _
  rw [Pi.add_apply, Pi.add_apply, shift_other hpq, zero_add, hq1, add_sub_assoc, add_sub_assoc, step_turn, e1, add_zero] at e2
  exact one_ne_zero e2

/-! ## As near as we like -/

/-- A state with every level raised by the factor `m`. -/
def raised (m : ℕ) (ψ : State → ℂ) : State → ℂ := fun θ => level m θ * ψ θ

/-- Raising does not change where a state is zero. -/
theorem ready_raised (m : ℕ) (r : Ready N q ψ) : Ready N q (raised m ψ) := fun θ h => by rw [raised, r θ h, mul_zero]

/-- Nor its weights. -/
theorem normSq_raised (m : ℕ) (ψ : State → ℂ) (θ : State) : Complex.normSq (raised m ψ θ) = Complex.normSq (ψ θ) := by
  have h := level_norm m θ
  rw [Complex.mul_conj] at h
  rw [raised, map_mul, show Complex.normSq (level m θ) = 1 by exact_mod_cast h, one_mul]

/-- The continuous states made of finitely many levels. -/
def finite : Submodule ℂ C(State, ℂ) := Submodule.span ℂ (level '' {n | n ≠ 0})

theorem level_mem {n : ℕ} (hn : n ≠ 0) : level n ∈ finite := Submodule.subset_span ⟨n, hn, rfl⟩

theorem level_one : level 1 = 1 := by
  ext θ
  rw [level_apply]
  exact Finset.prod_eq_one fun p hp => by simp [mem_primesOf] at hp

theorem finite_mul {f g : C(State, ℂ)} (hf : f ∈ finite) (hg : g ∈ finite) : f * g ∈ finite := by
  have h := Submodule.mul_mem_mul hf hg
  rw [finite, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  have : level a * level b = level (a * b) := ContinuousMap.ext fun θ => (level_mul ha hb θ).symm
  change level a * level b ∈ finite
  rw [this]
  exact level_mem (mul_ne_zero ha hb)

/-- A continuous state that some rise makes a finite sum of levels. -/
def Rises (f : C(State, ℂ)) : Prop := ∃ m ≠ 0, level m * f ∈ finite

theorem Rises.mul {f g : C(State, ℂ)} : Rises f → Rises g → Rises (f * g) := fun ⟨m, hm, hf⟩ ⟨n, hn, hg⟩ => by
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  have : level (m * n) * (f * g) = level m * f * (level n * g) := by
    ext θ
    simp only [ContinuousMap.mul_apply, level_mul hm hn]
    ring
  rw [this]
  exact finite_mul hf hg

theorem Rises.add {f g : C(State, ℂ)} : Rises f → Rises g → Rises (f + g) := fun ⟨m, hm, hf⟩ ⟨n, hn, hg⟩ => by
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  have : level (m * n) * (f + g) = level n * (level m * f) + level m * (level n * g) := by
    ext θ
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, level_mul hm hn]
    ring
  rw [this]
  exact finite.add_mem (finite_mul (level_mem hn) hf) (finite_mul (level_mem hm) hg)

theorem rises_const (c : ℂ) : Rises (algebraMap ℂ C(State, ℂ) c) := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [level_one, one_mul, Algebra.algebraMap_eq_smul_one, ← level_one]
  exact finite.smul_mem c (level_mem one_ne_zero)

/-- The states that rise, as an algebra. -/
def rising : StarSubalgebra ℂ C(State, ℂ) where
  carrier := {f | Rises f ∧ Rises (star f)}
  mul_mem' h1 h2 := ⟨h1.1.mul h2.1, by rw [star_mul]; exact h2.2.mul h1.2⟩
  add_mem' h1 h2 := ⟨h1.1.add h2.1, by rw [star_add]; exact h1.2.add h2.2⟩
  algebraMap_mem' c := ⟨rises_const c, by rw [← algebraMap_star_comm]; exact rises_const _⟩
  star_mem' h := ⟨h.2, by rw [star_star]; exact h.1⟩

theorem level_prime (p : Nat.Primes) (θ : State) : level p θ = AddCircle.toCircle (θ p) := by
  have h : primesOf p ⊆ {p} := fun x hx => by
    rw [mem_primesOf, p.2.primeFactors, Finset.mem_singleton] at hx
    exact Finset.mem_singleton.2 (Subtype.ext hx)
  rw [level_eq h, Finset.prod_singleton, p.2.factorization_self, Nat.cast_one, fourier_one]

theorem rising_dense : rising.topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y hxy => ?_
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hxy
  refine ⟨_, ⟨level p, ⟨⟨1, one_ne_zero, ?_⟩, ⟨p, p.2.ne_zero, ?_⟩⟩, rfl⟩, fun h => hp ?_⟩
  · rw [level_one, one_mul]
    exact level_mem p.2.ne_zero
  · have : level p * star (level p) = level 1 := by
      rw [level_one]
      exact ContinuousMap.ext fun θ => level_norm p θ
    rw [this]
    exact level_mem one_ne_zero
  · change level p x = level p y at h
    rw [level_prime, level_prime] at h
    exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h)

theorem memLp_raised (m : ℕ) {ψ : State → ℂ} (h : MemLp ψ 2 haar) : MemLp (raised m ψ) 2 haar := by
  refine h.of_le ((level m).continuous.aestronglyMeasurable.mul h.aestronglyMeasurable) (.of_forall fun θ => le_of_eq ?_)
  have := normSq_raised m ψ θ
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- **THEOREM** (as near as we like). Any state, once raised far enough, is within `ε` of the forward whole. -/
theorem forward_near {ψ : State → ℂ} (h : MemLp ψ 2 haar) {ε : ℝ} (hε : 0 < ε) :
    ∃ m ≠ 0, ∃ P ∈ forward, ‖P - (memLp_raised m h).toLp‖ < ε := by
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (ContinuousMap.toLp_denseRange ℂ haar ℂ (p := 2) (by simp)) h.toLp (ε / 2) (half_pos hε)
  have hc : f ∈ closure (rising : Set C(State, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, rising_dense]
    trivial
  set L : C(State, ℂ) →L[ℂ] Lp ℂ 2 haar := ContinuousMap.toLp 2 haar ℂ
  obtain ⟨_, ⟨g, hg, rfl⟩, hgb⟩ := Metric.mem_closure_iff.1
    (image_closure_subset_closure_image L.continuous ⟨f, hc, rfl⟩) (ε / 2) (half_pos hε)
  obtain ⟨m, hm, hP⟩ := hg.1
  have hfin : finite ≤ forward.comap L.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, hn, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  refine ⟨m, hm, L (level m * g), hfin hP, ?_⟩
  have e : ‖L (level m * g) - ((memLp_raised m h).toLp : Lp ℂ 2 haar)‖ = ‖L g - (h.toLp : Lp ℂ 2 haar)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Lp.coeFn_sub (L (level m * g)) (memLp_raised m h).toLp, Lp.coeFn_sub (L g) h.toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haar (level m * g), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haar g,
      (memLp_raised m h).coeFn_toLp, h.coeFn_toLp] with θ h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, h6, ContinuousMap.mul_apply, raised, ← mul_sub, norm_mul]
    have := level_norm m θ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    have h7 : ‖level m θ‖ ^ 2 = 1 := by exact_mod_cast this
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h7, one_mul]
  rw [e, ← dist_eq_norm]
  calc dist (L g) h.toLp ≤ dist (L g) (L f) + dist (L f) h.toLp := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) (by rwa [dist_comm])
    _ = ε := add_halves ε

/-- **THEOREM** (if a little is out of alignment, a little interference is left). `W` is where the state is aligned. -/
theorem nearly_aligned (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (s : Fin d → ModePhase) {ε : ℝ} (hε : 0 < ε)
    (out : ∫ θ in {θ | ∀ X, step N (θ (q X) - θ (p X) - s X) = 0}ᶜ, Complex.normSq (ψ θ) ∂haar ≤ ε)
    {a b : Fin d → ZMod N} (hab : a ≠ b) : ‖view N p h a b‖ ≤ 2 * √ε := by
  set W : Set State := {θ | ∀ X, step N (θ (q X) - θ (p X) - s X) = 0} with hW
  have mW : MeasurableSet W := by
    rw [hW, Set.ofPred_forall]
    refine MeasurableSet.iInter fun X => ?_
    have hm : Measurable fun θ : State => θ (q X) - θ (p X) - s X :=
      (continuous_apply (q X) |>.sub (continuous_apply (p X)) |>.sub continuous_const).measurable
    exact (measurable_step.comp hm) (measurableSet_singleton 0)
  have hi : Integrable (fun θ => Complex.normSq (ψ θ)) haar := by
    by_contra hne
    rw [integral_undef hne] at h1
    exact zero_ne_one h1
  set n : State → ℝ := fun θ => Complex.normSq (ψ θ)
  set o : State → ℝ := Wᶜ.indicator n
  have ho : Integrable o haar := hi.indicator mW.compl
  have n0 : ∀ θ, 0 ≤ n θ := fun θ => Complex.normSq_nonneg _
  have o0 : ∀ θ, 0 ≤ o θ := fun θ => Set.indicator_nonneg (fun θ _ => n0 θ) θ
  have t0 : 0 < √ε := Real.sqrt_pos.2 hε
  have move : ∀ (f : State → ℝ) (c : Fin d → ZMod N), ∫ θ, f (shift N p c + θ) ∂haar = ∫ θ, f θ ∂haar := fun f c =>
    integral_add_left_eq_self f _
  have im : ∀ {f : State → ℝ}, Integrable f haar → ∀ c : Fin d → ZMod N, Integrable (fun θ => f (shift N p c + θ)) haar :=
    fun hf c => hf.comp_add_left _
  -- two different readings are not both aligned
  have apart : ∀ θ, shift N p a + θ ∉ W ∨ shift N p b + θ ∉ W := fun θ => by
    by_contra! hc
    have e : ∀ c, shift N p c + θ ∈ W → ∀ X, step N (θ (q X) - θ (p X) - s X) = c X := fun c hc X => by
      have h0 := hc X
      have hq0 : shift N p c (q X) = 0 := extend_apply' _ _ _ fun ⟨Y, h⟩ => hpq Y X h
      have hp0 : shift N p c (p X) = turn (c X) := hp.extend_apply _ _ _
      rw [Pi.add_apply, Pi.add_apply, hq0, hp0] at h0
      have h2 := step_turn (c X) (0 + θ (q X) - (turn (c X) + θ (p X)) - s X)
      rw [h0, add_zero] at h2
      rw [← h2]
      congr 1
      abel
    exact hab (funext fun X => (e a hc.1 X).symm.trans (e b hc.2 X))
  have amgm : ∀ x y : ℝ, x * y ≤ x ^ 2 / √ε / 2 + √ε * y ^ 2 / 2 := fun x y => by
    have h2 := sq_nonneg (x - √ε * y)
    have : x * y * √ε ≤ (x ^ 2 / √ε / 2 + √ε * y ^ 2 / 2) * √ε := by
      field_simp
      nlinarith
    exact le_of_mul_le_mul_right this t0
  set g : State → ℝ := fun θ => o (shift N p a + θ) / √ε / 2 + √ε * n (shift N p b + θ) / 2 +
    (o (shift N p b + θ) / √ε / 2 + √ε * n (shift N p a + θ) / 2)
  have g0 : ∀ θ, 0 ≤ g θ := fun θ => by
    have := o0 (shift N p a + θ); have := o0 (shift N p b + θ)
    have := n0 (shift N p a + θ); have := n0 (shift N p b + θ)
    positivity
  have ig : Integrable g haar := ((((im ho a).div_const _).div_const _).add (((im hi b).const_mul _).div_const _)).add
    ((((im ho b).div_const _).div_const _).add (((im hi a).const_mul _).div_const _))
  have le : ∀ θ, ‖ψ (shift N p a + θ) * conj (ψ (shift N p b + θ))‖ ≤ g θ := fun θ => by
    have sq : ∀ θ, ‖ψ θ‖ ^ 2 = n θ := fun θ => (Complex.normSq_eq_norm_sq _).symm
    rw [norm_mul, RCLike.norm_conj]
    rcases apart θ with h' | h'
    · have e : o (shift N p a + θ) = n (shift N p a + θ) := Set.indicator_of_mem h' _
      have := amgm ‖ψ (shift N p a + θ)‖ ‖ψ (shift N p b + θ)‖
      rw [sq, sq] at this
      have h3 : 0 ≤ o (shift N p b + θ) / √ε / 2 + √ε * n (shift N p a + θ) / 2 := by
        have := o0 (shift N p b + θ); have := n0 (shift N p a + θ)
        positivity
      change _ ≤ _ + _
      rw [e]
      linarith
    · have e : o (shift N p b + θ) = n (shift N p b + θ) := Set.indicator_of_mem h' _
      have := amgm ‖ψ (shift N p b + θ)‖ ‖ψ (shift N p a + θ)‖
      rw [sq, sq] at this
      have h3 : 0 ≤ o (shift N p a + θ) / √ε / 2 + √ε * n (shift N p b + θ) / 2 := by
        have := o0 (shift N p a + θ); have := n0 (shift N p b + θ)
        positivity
      change _ ≤ _ + _
      rw [e, mul_comm ‖ψ (shift N p a + θ)‖]
      linarith
  have Ig : ∫ θ, g θ ∂haar ≤ 2 * √ε := by
    have e : ∫ θ, g θ ∂haar = (∫ θ, o θ ∂haar) / √ε + √ε := by
      have i1 : Integrable (fun θ => o (shift N p a + θ) / √ε / 2) haar := ((im ho a).div_const _).div_const _
      have i2 : Integrable (fun θ => √ε * n (shift N p b + θ) / 2) haar := ((im hi b).const_mul _).div_const _
      have i3 : Integrable (fun θ => o (shift N p b + θ) / √ε / 2) haar := ((im ho b).div_const _).div_const _
      have i4 : Integrable (fun θ => √ε * n (shift N p a + θ) / 2) haar := ((im hi a).const_mul _).div_const _
      change ∫ θ, (o (shift N p a + θ) / √ε / 2 + √ε * n (shift N p b + θ) / 2 +
        (o (shift N p b + θ) / √ε / 2 + √ε * n (shift N p a + θ) / 2)) ∂haar = _
      rw [integral_add (f := fun θ => _ + _) (g := fun θ => _ + _) (i1.add i2) (i3.add i4), integral_add i1 i2, integral_add i3 i4]
      simp only [integral_div, integral_const_mul, move o, move n]
      rw [show ∫ θ, n θ ∂haar = 1 from h1]
      ring
    have ho' : ∫ θ, o θ ∂haar ≤ ε := by rwa [integral_indicator mW.compl]
    have : (∫ θ, o θ ∂haar) / √ε ≤ √ε := by
      rw [div_le_iff₀ t0, Real.mul_self_sqrt hε.le]
      exact ho'
    linarith
  rw [view_apply]
  calc _ ≤ ∫ θ in read N p ⁻¹' {0}, g θ ∂haar := norm_integral_le_of_norm_le ig.integrableOn (.of_forall le)
    _ ≤ ∫ θ, g θ ∂haar := setIntegral_le_integral ig (.of_forall g0)
    _ ≤ _ := Ig

end

end DimensionalUnification.ForwardOnly

#print axioms DimensionalUnification.ForwardOnly.parts_are_primes
#print axioms DimensionalUnification.ForwardOnly.no_zero_product
#print axioms DimensionalUnification.ForwardOnly.never_ready
#print axioms DimensionalUnification.ForwardOnly.never_aligned
#print axioms DimensionalUnification.ForwardOnly.forward_near
#print axioms DimensionalUnification.ForwardOnly.nearly_aligned
