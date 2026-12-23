import DimensionalUnification.Whole

/-!
# 2. A record: some modes of the whole hold what others read

The whole is in one state `ψ`, an amplitude over the phases of all its modes. What is seen of it at the modes `p` is a matrix over the
readings (`view`). Its diagonal is the Born weights (`view_diag`). Off the diagonal is the interference between the readings.

A record is an agreement inside the whole. Other modes `q` stand where the modes `p` stand (`Holds`). Nothing is added to the whole, and
nothing is outside it.

* `record`: **then the interference is gone, and the view is the record**: the Born weights and nothing else.
* `one_state`: **one state has room for every record.** There is one state of the whole in which every weighing of every reading is a record,
  given how the other modes stand. So nothing outside the whole says which record is meant: the rest of the whole does.

Amplitudes and Born weights are quantum mechanics, and are taken. Such an exact agreement is a limit: a state whose energy is never
negative comes as near to it as we like and does not reach it (`ForwardOnly`, in the workshop repository). What makes the modes agree is
not shown.
-/

namespace DimensionalUnification

open MeasureTheory Set Function Matrix
open scoped ComplexConjugate

noncomputable section

variable {N d : ℕ} [NeZero N] {p q : Fin d → Nat.Primes} {ψ : State → ℂ}

/-- The phase `k` steps round. -/
def turn (k : ZMod N) : Phase := ((2 * Real.pi * k.val / N : ℝ) : Phase)

theorem step_turn (k : ZMod N) (θ : Phase) : step N (turn k + θ) = k + step N θ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    have e : (2 * Real.pi * k.val / N + x) * N / (2 * Real.pi) = ((k.val : ℤ) : ℝ) + x * N / (2 * Real.pi) := by
      push_cast; field_simp
    change step N (((2 * Real.pi * k.val / N + x : ℝ)) : Phase) = k + step N (x : Phase)
    rw [step_coe, step_coe, e, Int.floor_intCast_add]
    push_cast
    rw [ZMod.natCast_zmod_val]

theorem measurable_read (p : Fin d → Nat.Primes) : Measurable (read N p) := by
  refine measurable_pi_iff.2 fun X => (measurable_from_quotient.2 ?_ : Measurable (step N)).comp (measurable_pi_apply (p X))
  have : Measurable fun x : ℝ => ⌊x * N / (2 * Real.pi)⌋ := Int.measurable_floor.comp (by fun_prop)
  exact (measurable_from_top (f := fun z : ℤ => (z : ZMod N))).comp this

theorem measurableSet_read (p : Fin d → Nat.Primes) (c : Fin d → ZMod N) : MeasurableSet (read N p ⁻¹' {c}) :=
  measurable_read p (measurableSet_singleton c)

/-- The modes `p` turned by `c` steps, and no others. -/
def shift (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (c : Fin d → ZMod N) : State := extend p (fun X => turn (c X)) 0

theorem read_shift (hp : Injective p) (c : Fin d → ZMod N) (θ : State) : read N p (shift N p c + θ) = c + read N p θ :=
  funext fun X => by simp only [read, shift, Pi.add_apply, hp.extend_apply, step_turn]

/-- The share of `|ψ|²` on each reading. -/
def born (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (ψ : State → ℂ) (c : Fin d → ZMod N) : ℝ :=
  ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar

/-- What is seen at the modes `p`: how the state at the reading `a` interferes with the state at the reading `b`. -/
def view (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (ψ : State → ℂ) : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℂ :=
  fun a b => ∫ θ in read N p ⁻¹' {0}, ψ (shift N p a + θ) * conj (ψ (shift N p b + θ)) ∂haar

/-- Turning the whole takes the part where `p` reads `0` to the part where it reads `c`. -/
theorem integral_shift (hp : Injective p) (c : Fin d → ZMod N) (f : State → ℝ) :
    ∫ θ in read N p ⁻¹' {0}, f (shift N p c + θ) ∂haar = ∫ θ in read N p ⁻¹' {c}, f θ ∂haar := by
  have e : (shift N p c + ·) ⁻¹' (read N p ⁻¹' {c}) = read N p ⁻¹' {0} := by ext θ; simp [read_shift hp]
  rw [← (measurePreserving_add_left haar (shift N p c)).setIntegral_preimage_emb (measurableEmbedding_addLeft _) f, e]

theorem view_diag (hp : Injective p) (c : Fin d → ZMod N) : view N p ψ c c = (born N p ψ c : ℂ) := by
  rw [born, ← integral_shift hp, ← integral_complex_ofReal]
  simp only [view, Complex.mul_conj]

/-- **The modes `q` hold what the modes `p` read**, wherever the state is not zero. -/
def Holds (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (ψ : State → ℂ) : Prop := ∀ θ, ψ θ ≠ 0 → read N q θ = read N p θ

/-- **THEOREM** (the view is the record). Let other modes hold the reading. Then no interference is left. -/
theorem record (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : Holds N p q ψ) :
    view N p ψ = diagonal fun c => (born N p ψ c : ℂ) := by
  ext a b
  rw [diagonal_apply]
  split_ifs with hab
  · rw [← hab, view_diag hp]
  · refine integral_eq_zero_of_ae (.of_forall fun θ => ?_)
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    have still : ∀ c, read N q (shift N p c + θ) = read N q θ := fun c => funext fun Y => by
      have : ¬ ∃ X, p X = q Y := fun ⟨X, e⟩ => hpq X Y e
      simp [read, shift, this]
    have e1 := h _ h1
    have e2 := h _ ((map_ne_zero _).1 h2)
    rw [still, read_shift hp] at e1 e2
    exact hab (add_right_cancel (e1.symm.trans e2))

/-- The whole favours no reading. -/
theorem share (hp : Injective p) (c : Fin d → ZMod N) : haar.real (read N p ⁻¹' {c}) = 1 / (N : ℝ) ^ d := by
  have same : ∀ c, haar.real (read N p ⁻¹' {c}) = haar.real (read N p ⁻¹' {0}) := fun c => by
    simpa using (integral_shift hp c fun _ => 1).symm
  have all : ∑ c, haar.real (read N p ⁻¹' {c}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ fun c _ => measurableSet_read p c, Finset.coe_univ, preimage_univ, probReal_univ]
  have hN : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at all
  rw [same, eq_div_iff hN, mul_comm]
  exact_mod_cast all

/-- The state in which `q` holds what `p` reads, with the weights `P`. -/
def written (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (P : (Fin d → ZMod N) → ℝ) (θ : State) : ℂ :=
  if read N q θ = read N p θ then (√(P (read N p θ) * (N : ℝ) ^ (d + d)) : ℝ) else 0

theorem born_written (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) {P : (Fin d → ZMod N) → ℝ} (hP : ∀ c, 0 ≤ P c) :
    born N p (written N p q P) = P := by
  funext c
  have hM : 0 < (N : ℝ) ^ (d + d) := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have both : read N p ⁻¹' {c} ∩ read N q ⁻¹' {c} = read N (Fin.append p q) ⁻¹' {Fin.append c c} := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, Fin.forall_fin_add, read, Fin.append_left, Fin.append_right]
  have e : ∀ θ ∈ read N p ⁻¹' {c}, Complex.normSq (written N p q P θ) =
      (read N q ⁻¹' {c}).indicator (fun _ => P c * (N : ℝ) ^ (d + d)) θ := fun θ hθ => by
    have hθ : read N p θ = c := hθ
    by_cases h : read N q θ = c
    · rw [indicator_of_mem h, written, ite_eq_left (h.trans hθ.symm), hθ, Complex.normSq_ofReal,
        Real.mul_self_sqrt (mul_nonneg (hP c) hM.le)]
    · rw [indicator_of_notMem h, written, ite_eq_right fun e => h (e.trans hθ), map_zero]
  rw [born, setIntegral_congr_fun (measurableSet_read p c) e, setIntegral_indicator (measurableSet_read q c), setIntegral_const, both,
    share (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩), smul_eq_mul]
  field_simp

open scoped Classical in
/-- The state **given how the rest of the whole stands**: the modes `p` and `q` are free, and the others are where `φ` has them. -/
def given (p q : Fin d → Nat.Primes) (ψ : State → ℂ) (φ : State) : State → ℂ :=
  fun θ => ψ ((range p ∪ range q).piecewise θ φ)

/-- A phase as a share, from `0` to `1`. -/
def dial (θ : Phase) : ℝ := (1 + (θ.toCircle : ℂ).re) / 2

theorem measurable_dial : Measurable dial := by unfold dial; fun_prop

theorem dial_onto {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∃ θ, dial θ = x := by
  refine ⟨(Real.arccos (2 * x - 1) : ℝ), ?_⟩
  rw [dial, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul, Complex.exp_ofReal_mul_I_re,
    Real.cos_arccos (by linarith) (by linarith)]
  ring

theorem measurable_pick {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    {n : State → ι} {F : ι → State → E} (hn : Measurable n) (hF : ∀ i, Measurable (F i)) : Measurable fun θ => F (n θ) θ :=
  (measurable_from_prod_countable_right (f := fun x : ι × State => F x.1 x.2) hF).comp (hn.prodMk measurable_id)

/-- **THEOREM** (one state has room for every record). In one state of the whole, every weighing of every reading of `p` is a record, given
how the other modes stand. -/
theorem one_state (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) :
    ∃ ψ : State → ℂ, Measurable ψ ∧ ∀ (N : ℕ) [NeZero N] (P : (Fin d → ZMod N) → ℝ), (∀ c, 0 ≤ P c) → ∑ c, P c = 1 →
      ∃ φ, Holds N p q (given p q ψ φ) ∧ born N p (given p q ψ φ) = P := by
  -- one other mode says how fine the reading is, and one for each reading says its weight
  have : Infinite ↥(range p ∪ range q)ᶜ := ((finite_range p).union (finite_range q)).infinite_compl.to_subtype
  obtain ⟨⟨l, hl⟩⟩ : Nonempty (Option (Σ n : ℕ, Fin d → ZMod (n + 1)) ↪ ↥(range p ∪ range q)ᶜ) := by
    have : Countable (Option (Σ n : ℕ, Fin d → ZMod (n + 1))) := inferInstance
    exact ⟨(nonempty_embedding_nat _).some.trans (Infinite.natEmbedding _)⟩
  let n (θ : State) : ℕ := ⌊(dial (θ (l none)))⁻¹⌋₊ - 1
  let F (k : ℕ) (θ : State) : ℂ := written (k + 1) p q (fun c => dial (θ (l (some ⟨k, c⟩)))) θ
  refine ⟨fun θ => F (n θ) θ, measurable_pick ?_ fun k => ?_, fun N _ P hP h1 => ?_⟩
  · have h : Measurable fun θ : State => (dial (θ (l none)))⁻¹ := (measurable_dial.comp (measurable_pi_apply (l none : Nat.Primes))).inv
    exact (measurable_from_top (f := fun k : ℕ => k - 1)).comp (Nat.measurable_floor.comp h)
  · have h := measurable_pick (F := fun c θ => dial (θ (l (some ⟨k, c⟩)))) (measurable_read (N := k + 1) p)
      fun c => measurable_dial.comp (measurable_pi_apply _)
    exact Measurable.ite (measurableSet_eq_fun (measurable_read q) (measurable_read p))
      (Complex.measurable_ofReal.comp (h.mul_const _).sqrt) measurable_const
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    have le1 : ∀ c, P c ≤ 1 := fun c => h1 ▸ Finset.single_le_sum (fun c _ => hP c) (Finset.mem_univ c)
    have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
    obtain ⟨a, ha⟩ := dial_onto (x := ((m + 1 : ℕ) : ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ hm)
    choose b hb using fun c => dial_onto (hP c) (le1 c)
    let φ : State := extend (fun o => (l o : Nat.Primes)) (fun o => o.elim a fun s => if h : s.1 = m then b (h ▸ s.2) else 0) 0
    have hφ : ∀ o, φ (l o) = _ := (Subtype.val_injective.comp hl).extend_apply _ _
    have e : given p q (fun θ => F (n θ) θ) φ = written (m + 1) p q P := by
      funext θ
      have hr : ∀ o, (l o : Nat.Primes) ∉ range p ∪ range q := fun o => (l o).2
      have hn : ⌊(dial a)⁻¹⌋₊ - 1 = m := by rw [ha, inv_inv, Nat.floor_natCast, Nat.add_sub_cancel]
      have rp : read (m + 1) p ((range p ∪ range q).piecewise θ φ) = read (m + 1) p θ :=
        funext fun X => by rw [read, piecewise_eq_of_mem _ _ _ (mem_union_left _ (mem_range_self X)), read]
      have rq : read (m + 1) q ((range p ∪ range q).piecewise θ φ) = read (m + 1) q θ :=
        funext fun X => by rw [read, piecewise_eq_of_mem _ _ _ (mem_union_right _ (mem_range_self X)), read]
      simp only [given, F, n, piecewise_eq_of_notMem _ _ _ (hr _), hφ, Option.elim]
      rw [hn]
      simp only [written, rp, rq, dite_true, hb]
    exact ⟨φ, e ▸ fun θ h => by_contra fun hne => h (ite_eq_right hne), e ▸ born_written hp hq hpq hP⟩

end

end DimensionalUnification

#print axioms DimensionalUnification.record
#print axioms DimensionalUnification.one_state
