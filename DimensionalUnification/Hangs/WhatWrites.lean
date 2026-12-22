import DimensionalUnification.Hangs.MakingARecord

/-!
# What writes: the whole's free history does not, its composite modes only relabel

`MakingARecord.write` turns each holder `q X` by the step that mode `p X` stands at. This file asks what in the whole could do that.

**1. The free history never writes.** A map that commutes with every translation is a translation (`commutes_translation`). The
whole's history is translation by `flow t`. `write` is not a translation (`write_not_translation`), so it is no `flow t`
(`write_not_flow`). At the level of states: from ready holders a fixed turn of each mode never brings holder and read mode into
agreement everywhere (`translate_not_agree`, pointwise; the Haar-level independence statement is not proved here), while `write` does (`MakingARecord.after_agree`).

**2. The composite modes.** Mode `n = ∏ r ^ aᵣ` stands at `∑ aᵣ · (phase of r)` (`compositePhase`), and along the history at
`t · log n` exactly (`compositePhase_flow`); for two primes at `θ p + θ q` (`compositePhase_mul`). The continuous write `cwrite`
turns holder `q X` by the phase of `p X`, so afterwards the holder stands where the composite mode `p X · q X` stood
(`cwrite_holder`). It is a continuous automorphism of the torus (`cwriteEquiv`), so reversible and Haar-preserving
(`measurePreserving_cwrite`), and it carries the history to a free history whose holders run at `log (p X · q X)`
(`cwrite_flow`): no interaction is added. `write` is `cwrite` less the part of the read phase below one step (`cwrite_sub_write`,
`step_remainder`); they agree exactly when the read modes stand on step boundaries (`write_eq_cwrite`).

**But it is only a relabelling.** The phase of `p q` is a function of the phases of `p` and `q`; reading it adds no degree of freedom.
From ready holders `cwrite` does not bring holder and read mode into agreement (`cwrite_not_agree`): a holder inside its first
step carries the read mode over a step boundary. (Not proved here: that only holders standing exactly at
zero agree, a measure-zero set.) Every continuous automorphism is additive; `write` is not (`write_not_additive`).

**What `write` adds** over the whole's own composite modes is the snap: the holder is turned by the *step* the read mode stands at
(`turn (step N ·)`), not by its phase. That term is discontinuous and non-additive. It is what makes the two steps equal, and a record
does not need it: after `cwrite` the view has lost its interference all the same (`RecordIsAlignment.smooth_record`). Nothing here says
when either acts: the relabelling holds at every label alike.
-/

namespace DimensionalUnification.WhatWrites

open MeasureTheory Function
open DimensionalUnification.Whole DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
  DimensionalUnification.MakingARecord

noncomputable section

variable {d N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes}

/-! ## 1. The free history never writes -/

/-- A change that commutes with every translation is a translation. -/
theorem commutes_translation {f : State → State} (h : ∀ u θ, f (u + θ) = u + f θ) (θ : State) : f θ = f 0 + θ := by
  rw [add_comm, ← h θ 0, add_zero]

theorem read_zero (p : Fin d → Nat.Primes) : read N p 0 = 0 :=
  funext fun X => by simpa [WholeRecord.read] using step_coe (N := N) 0

theorem read_holder_write (hq : Injective q) (θ : State) : read N q (write N p q θ) = read N p θ + read N q θ := by
  rw [write, read_shift hq]

/-- **THEOREM** (`write` is not a translation). -/
theorem write_not_translation (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (hN : 2 ≤ N) (hd : 0 < d) :
    ¬ ∃ u : State, ∀ θ, write N p q θ = u + θ := by
  rintro ⟨u, hu⟩
  have hqp : ∀ X Y, q X ≠ p Y := fun X Y h => hpq Y X h.symm
  have k1 := congrArg (read N q) (hu (shift N p (fun _ => 1) + 0))
  have k0 := congrArg (read N q) (hu 0)
  rw [read_holder_write hq, read_shift hp, read_other hqp, add_left_comm, read_other hqp] at k1
  rw [read_holder_write hq] at k0
  have e : (fun _ : Fin d => (1 : ZMod N)) = 0 := by
    have := k1.trans k0.symm
    rwa [add_assoc, add_eq_right] at this
  have : Fact (1 < N) := ⟨hN⟩
  exact one_ne_zero (congrFun e ⟨0, hd⟩)

/-- **THEOREM** (the free history never writes). -/
theorem write_not_flow (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (hN : 2 ≤ N) (hd : 0 < d) (t : ℝ) :
    write N p q ≠ (flow t + ·) := fun h => write_not_translation hp hq hpq hN hd ⟨flow t, fun θ => congrFun h θ⟩

/-- **THEOREM** (a fixed turn of each mode does not make the steps equal). From ready holders and undisturbed read modes (`blank`), after any
translation `u` some state that is there has holder and read mode disagreeing. -/
theorem translate_not_agree (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (hN : 2 ≤ N) (hd : 0 < d) (u : State) :
    ∃ θ, blank N q (-u + θ) ≠ 0 ∧ read N q θ ≠ read N p θ := by
  have hqp : ∀ X Y, q X ≠ p Y := fun X Y h => hpq Y X h.symm
  have there : ∀ c : Fin d → ZMod N, blank N q (-u + (shift N p c + u)) ≠ 0 := fun c => by
    have hr : read N q (-u + (shift N p c + u)) = 0 := by
      rw [add_left_comm, neg_add_cancel, add_zero, ← add_zero (shift N p c), read_other hqp, read_zero]
    rw [blank, Set.indicator_of_mem (by exact hr)]
    have : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  by_cases h : read N q u = read N p u
  · refine ⟨shift N p (fun _ => 1) + u, there _, fun h' => ?_⟩
    rw [read_other hqp, read_shift hp, h, right_eq_add] at h'
    have : Fact (1 < N) := ⟨hN⟩
    exact one_ne_zero (congrFun h' ⟨0, hd⟩)
  · refine ⟨shift N p 0 + u, there 0, ?_⟩
    rwa [read_other hqp, read_shift hp, zero_add]

/-! ## 2. The composite modes -/

/-- The phase of a prime mode, read off a natural number (`0` if it is not prime). -/
def primePhase (θ : State) (r : ℕ) : ModePhase := if h : r.Prime then θ ⟨r, h⟩ else 0

/-- **The phase of mode `n`**: as many turns of each prime as it divides `n`. -/
def compositePhase (n : ℕ) (θ : State) : ModePhase := n.factorization.sum fun r a => a • primePhase θ r

/-- **THEOREM** (the whole's history carries every `log n`). -/
theorem compositePhase_flow {n : ℕ} (t : ℝ) : compositePhase n (flow t) = ((t * Real.log n : ℝ) : ModePhase) := by
  have e : ∀ x : ℝ, (x : ModePhase) = QuotientAddGroup.mk' _ x := fun _ => rfl
  rw [Real.log_nat_eq_sum_factorization, Finsupp.mul_sum, e, Finsupp.sum, map_sum, compositePhase, Finsupp.sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r.Prime := Nat.prime_of_mem_primeFactors (by simpa using hr)
  simp only [primePhase, hr', ↓reduceDIte]
  change (_ : ℕ) • ((t * Real.log (r : ℝ) : ℝ) : ModePhase) = _
  rw [e, ← map_nsmul, nsmul_eq_mul]
  congr 1
  ring

theorem compositePhase_prime (r : Nat.Primes) (θ : State) : compositePhase r θ = θ r := by
  simp [compositePhase, Finsupp.sum_single_index, primePhase, r.prop]
  rfl

/-- **THEOREM** (the phase of `p q`). -/
theorem compositePhase_mul (r s : Nat.Primes) (θ : State) : compositePhase (r * s) θ = θ r + θ s := by
  rw [← compositePhase_prime r θ, ← compositePhase_prime s θ, compositePhase,
    Nat.factorization_mul r.prop.ne_zero s.prop.ne_zero, Finsupp.sum_add_index' (h := fun r a => a • primePhase θ r) (fun _ => zero_smul ℕ _)
      fun _ _ _ => add_smul _ _ _]
  rfl

/-- **The continuous write**: each holder `q X` turns by the phase of `p X`. -/
def cwrite (p q : Fin d → Nat.Primes) (θ : State) : State := extend q (fun X => θ (p X)) 0 + θ

/-- And back. -/
def cunwrite (p q : Fin d → Nat.Primes) (θ : State) : State := -extend q (fun X => θ (p X)) 0 + θ

theorem cwrite_read (hpq : ∀ X Y, p X ≠ q Y) (θ : State) (X : Fin d) : cwrite p q θ (p X) = θ (p X) := by
  rw [cwrite, Pi.add_apply, extend_apply' _ _ _ fun ⟨Y, h⟩ => hpq X Y h.symm, Pi.zero_apply, zero_add]

theorem cunwrite_read (hpq : ∀ X Y, p X ≠ q Y) (θ : State) (X : Fin d) : cunwrite p q θ (p X) = θ (p X) := by
  rw [cunwrite, Pi.add_apply, Pi.neg_apply, extend_apply' _ _ _ fun ⟨Y, h⟩ => hpq X Y h.symm, Pi.zero_apply, neg_zero,
    zero_add]

/-- **THEOREM** (the holder becomes the composite mode). Afterwards holder `q X` stands where mode `p X · q X` stood. -/
theorem cwrite_holder (hq : Injective q) (θ : State) (X : Fin d) :
    cwrite p q θ (q X) = compositePhase (p X * q X) θ := by
  rw [compositePhase_mul, cwrite, Pi.add_apply, hq.extend_apply]

theorem cwrite_add (a b : State) : cwrite p q (a + b) = cwrite p q a + cwrite p q b := by
  have : extend q (fun X => (a + b) (p X)) (0 : Nat.Primes → ModePhase) =
      extend q (fun X => a (p X)) 0 + extend q (fun X => b (p X)) 0 := by
    funext r
    simp only [extend_def, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> simp
  rw [cwrite, cwrite, cwrite, this]
  abel

theorem continuous_cwrite' (f : State → State) (hf : Continuous f) :
    Continuous fun θ => extend q (fun X => f θ (p X)) (0 : Nat.Primes → ModePhase) := by
  refine continuous_pi fun r => ?_
  simp only [extend_def, Pi.zero_apply]
  split_ifs
  · exact (continuous_apply _).comp hf
  · exact continuous_const

/-- **Writing as a continuous automorphism of the whole.** -/
def cwriteEquiv (hpq : ∀ X Y, p X ≠ q Y) : State ≃ₜ+ State where
  toFun := cwrite p q
  invFun := cunwrite p q
  left_inv θ := by
    simp only [cunwrite, cwrite]
    rw [show (fun X => (extend q (fun X => θ (p X)) 0 + θ) (p X)) = fun X => θ (p X) from
      funext fun X => cwrite_read hpq θ X, neg_add_cancel_left]
  right_inv θ := by
    simp only [cunwrite, cwrite]
    rw [show (fun X => (-extend q (fun X => θ (p X)) 0 + θ) (p X)) = fun X => θ (p X) from
      funext fun X => cunwrite_read hpq θ X, add_neg_cancel_left]
  map_add' := cwrite_add
  continuous_toFun := (continuous_cwrite' id continuous_id).add continuous_id
  continuous_invFun := (continuous_cwrite' id continuous_id).neg.add continuous_id

/-- **THEOREM** (the continuous write keeps the whole's measure). -/
theorem measurePreserving_cwrite (hpq : ∀ X Y, p X ≠ q Y) : MeasurePreserving (cwrite p q) haar haar := by
  have := ContinuousAddEquiv.isAddHaarMeasure_map haar (cwriteEquiv hpq)
  exact ⟨(cwriteEquiv hpq).continuous.measurable,
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (haar.map (cwriteEquiv hpq)) haar⟩

/-- **THEOREM** (no interaction is added). The written history is a free history: the read modes run at `log p X` and the holders
at `log (p X · q X)`. -/
theorem cwrite_flow (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (θ : State) (t : ℝ) :
    cwrite p q (flow t + θ) = cwrite p q (flow t) + cwrite p q θ ∧
      (∀ X, cwrite p q (flow t) (q X) = ((t * Real.log (p X * q X : ℕ) : ℝ) : ModePhase)) ∧
      ∀ X, cwrite p q (flow t) (p X) = flow t (p X) :=
  ⟨cwrite_add _ _, fun X => by rw [cwrite_holder hq, compositePhase_flow], cwrite_read hpq _⟩

/-- The part of a phase below its step. -/
def remainder (N : ℕ) [NeZero N] (x : ModePhase) : ModePhase := x - turn (step N x)

/-- **The gap is less than one step.** -/
theorem step_remainder (x : ModePhase) : step N (remainder N x) = 0 := by
  have h := step_turn (step N x) (remainder N x)
  rw [remainder, add_sub_cancel] at h
  exact left_eq_add.1 h

/-- **THEOREM** (`write` against `cwrite`). They differ on the holders by the read phase's remainder below one step. -/
theorem cwrite_sub_write (θ : State) :
    cwrite p q θ - write N p q θ = extend q (fun X => remainder N (θ (p X))) 0 := by
  funext r
  simp only [cwrite, write, shift, WholeRecord.read, Pi.sub_apply, Pi.add_apply, extend_def, Pi.zero_apply, remainder]
  split_ifs <;> abel

/-- **THEOREM** (they agree on the step lattice). If every read mode stands on a step boundary, `write` is `cwrite`. -/
theorem write_eq_cwrite {θ : State} (h : ∀ X, θ (p X) = turn (step N (θ (p X)))) : write N p q θ = cwrite p q θ := by
  rw [← sub_eq_zero, ← neg_sub, cwrite_sub_write, neg_eq_zero]
  funext r
  simp only [extend_def, Pi.zero_apply, remainder]
  split_ifs with hr
  · rw [← h, sub_self]
  · rfl

/-! ## 3. Only a relabelling: what `write` adds -/

theorem step_frac {x c : ℝ} {k : ℤ} (e : x * N / (2 * Real.pi) = c) (h0 : (k : ℝ) ≤ c) (h1 : c < k + 1) :
    step N (x : ModePhase) = (k : ZMod N) := by
  rw [step_coe, e, Int.floor_eq_iff.2 ⟨h0, h1⟩]

theorem shift_zero : shift N q 0 = 0 := by
  funext r
  by_cases h : ∃ X, q X = r <;> simp [shift, turn, extend_def, h]

/-- **THEOREM** (the composite relabelling does not make the steps equal). From ready holders and undisturbed read modes, after `cwrite` some state
that is there has holder and read mode disagreeing: a holder inside its first step carries the read mode over a step boundary. -/
theorem cwrite_not_agree (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (hN : 2 ≤ N) (hd : 0 < d) :
    ∃ θ, blank N q (cunwrite p q θ) ≠ 0 ∧ read N q θ ≠ read N p θ := by
  have hqp : ∀ X Y, q X ≠ p Y := fun X Y h => hpq Y X h.symm
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hπ := Real.pi_pos.ne'
  set a : ModePhase := ((3 * Real.pi / (2 * N) : ℝ) : ModePhase)
  set b : ModePhase := ((Real.pi / N : ℝ) : ModePhase)
  set θ₀ : State := extend p (fun _ => a) (extend q (fun _ => b) 0)
  have hθp : ∀ X, θ₀ (p X) = a := fun X => hp.extend_apply _ _ _
  have hθq : ∀ X, θ₀ (q X) = b := fun X => by
    rw [show θ₀ (q X) = extend p (fun _ => a) (extend q (fun _ => b) 0) (q X) from rfl, extend_apply' _ _ _ fun ⟨Y, h⟩ => hqp X Y h.symm, hq.extend_apply]
  have sa : step N a = 0 := by
    simpa using step_frac (N := N) (k := 0) (c := 3 / 4) (by field_simp; ring) (by norm_num) (by norm_num)
  have sb : step N b = 0 := by
    simpa using step_frac (N := N) (k := 0) (c := 1 / 2) (by field_simp) (by norm_num) (by norm_num)
  have sab : step N (a + b) = 1 := by
    have e : a + b = ((5 * Real.pi / (2 * N) : ℝ) : ModePhase) := by
      rw [← AddCircle.coe_add]; congr 1; field_simp; norm_num
    rw [e]
    simpa using step_frac (N := N) (k := 1) (c := 5 / 4) (by field_simp; ring) (by norm_num) (by norm_num)
  refine ⟨cwrite p q θ₀, ?_, fun h => ?_⟩
  · have back : cunwrite p q (cwrite p q θ₀) = θ₀ := (cwriteEquiv hpq).left_inv θ₀
    rw [back, blank, Set.indicator_of_mem]
    · have : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    · exact funext fun X => by simp only [WholeRecord.read, hθq, sb, Pi.zero_apply]
  · have h0 := congrFun h ⟨0, hd⟩
    simp only [WholeRecord.read] at h0
    rw [cwrite_read hpq, cwrite, Pi.add_apply, hq.extend_apply, hθp, hθq, sab, sa] at h0
    have : Fact (1 < N) := ⟨hN⟩
    exact one_ne_zero h0

/-- **THEOREM** (`write` is no automorphism of the whole). It is not additive, while every continuous automorphism, and so every
relabelling by composite modes, is. -/
theorem write_not_additive (hp : Injective p) (hq : Injective q) (hN : 2 ≤ N) (hd : 0 < d) :
    ∃ a : State, write N p q (a + a) ≠ write N p q a + write N p q a := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hπ := Real.pi_pos.ne'
  set a : State := extend p (fun _ => ((Real.pi / N : ℝ) : ModePhase)) 0
  have ra : read N p a = 0 := funext fun X => by
    simpa [WholeRecord.read, a, hp.extend_apply] using
      step_frac (N := N) (k := 0) (c := 1 / 2) (by field_simp) (by norm_num) (by norm_num)
  have raa : read N p (a + a) = fun _ => 1 := funext fun X => by
    have e : a (p X) + a (p X) = ((2 * Real.pi / N : ℝ) : ModePhase) := by
      rw [show a (p X) = _ from hp.extend_apply _ _ _, ← AddCircle.coe_add]; congr 1; ring
    simp only [WholeRecord.read, Pi.add_apply, e]
    simpa using step_frac (N := N) (k := 1) (c := 1) (by field_simp) (by norm_num) (by norm_num)
  refine ⟨a, fun h => ?_⟩
  have wa : write N p q a = a := by rw [write, ra, shift_zero, zero_add]
  rw [wa] at h
  have k := congrArg (read N q) h
  rw [read_holder_write hq, raa, add_eq_right] at k
  have : Fact (1 < N) := ⟨hN⟩
  exact one_ne_zero (congrFun k ⟨0, hd⟩)

/-! ## A witness -/

private def P2 : Nat.Primes := ⟨2, Nat.prime_two⟩
private def P3 : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- **Witness**: reading mode `2` into holder `3`, two steps a turn. -/
theorem witness :
    (¬ ∃ u : State, ∀ θ, write 2 (fun _ : Fin 1 => P2) (fun _ => P3) θ = u + θ) ∧
      (∃ θ, blank 2 (fun _ : Fin 1 => P3) (cunwrite (fun _ : Fin 1 => P2) (fun _ => P3) θ) ≠ 0 ∧
        read 2 (fun _ : Fin 1 => P3) θ ≠ read 2 (fun _ => P2) θ) ∧
      ∃ a : State, write 2 (fun _ : Fin 1 => P2) (fun _ => P3) (a + a) ≠
        write 2 (fun _ : Fin 1 => P2) (fun _ => P3) a + write 2 (fun _ : Fin 1 => P2) (fun _ => P3) a := by
  have hi : ∀ r : Nat.Primes, Injective fun _ : Fin 1 => r := fun _ => injective_of_subsingleton _
  have hpq : ∀ X Y : Fin 1, (fun _ => P2) X ≠ (fun _ => P3) Y := fun _ _ h => by
    have := congrArg Subtype.val h
    simp [P2, P3] at this
  exact ⟨write_not_translation (hi _) (hi _) hpq le_rfl one_pos, cwrite_not_agree (hi _) (hi _) hpq le_rfl one_pos,
    write_not_additive (hi _) (hi _) le_rfl one_pos⟩

end

end DimensionalUnification.WhatWrites

#print axioms DimensionalUnification.WhatWrites.write_not_translation
#print axioms DimensionalUnification.WhatWrites.write_not_flow
#print axioms DimensionalUnification.WhatWrites.translate_not_agree
#print axioms DimensionalUnification.WhatWrites.compositePhase_flow
#print axioms DimensionalUnification.WhatWrites.compositePhase_mul
#print axioms DimensionalUnification.WhatWrites.cwrite_holder
#print axioms DimensionalUnification.WhatWrites.measurePreserving_cwrite
#print axioms DimensionalUnification.WhatWrites.cwrite_flow
#print axioms DimensionalUnification.WhatWrites.cwrite_sub_write
#print axioms DimensionalUnification.WhatWrites.write_eq_cwrite
#print axioms DimensionalUnification.WhatWrites.cwrite_not_agree
#print axioms DimensionalUnification.WhatWrites.write_not_additive
#print axioms DimensionalUnification.WhatWrites.witness
