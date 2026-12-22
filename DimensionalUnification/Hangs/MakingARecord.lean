import DimensionalUnification.Hangs.WholeCut

/-!
# Making a record: how the whole changes

A record is made inside the whole. Some modes `p` are read. Other modes `q` hold what is read. Nothing outside the whole takes part.

**The change** (`write`): each holder turns by as many steps as its mode stands at. It is reversible, and it keeps the whole's measure
(`measurePreserving_write`). The whole's state goes from `ψ` to `after ψ`, and `after_undone` gets `ψ` back.

* `after_agree`: if the holders were ready, at their first step, then afterwards the holders and the modes that they read stand at the same
  steps, everywhere.
* `written_view`: so the view of the modes that were read loses all its interference, and becomes the record: the Born weights,
  and nothing else. No collapse is added. `written_entropy`: its entropy is that of the record.
* `holders_hold`: the holders have the same weights. So the record can be read from either side.
* `nothing_written`: **a holder must be made ready.** If turning the holders by steps does not change `ψ`, then writing does not either.
  An undisturbed mode is of this kind, so the undisturbed whole writes nothing on itself, if a holder is read by where it stands. In
  `Mutual` a mode is read by its beat. Then an undisturbed mode is ready as it is, and each of the two records the other.
* `one_record`: with ready holders and the read modes undisturbed, the view's entropy goes from `0` to `d log N`.

So the entropy that `WholeCut` found to belong to the writing appears here, in one reversible change of the whole. That a measurement
can be put in this way is von Neumann's (1932). What is new here is only that it is done in the whole of the prime modes.

**Not shown.** What makes the whole change by `write`. The whole's own history turns every mode at its own rate and no mode by what
another reads, so `write` is not a part of it. Alignment (`Alignment`) says when a visit registers and not that it acts like this.
While the holders can be got at, the writing can be undone: `RecordLasts` says why a record lasts. Getting them ready is an erasure, and
`Core/Heat` gives its cost.

**A limit.** If the whole's states wind forwards only, so that energy is never negative (`Levels`), then no state is exactly ready
(`ForwardOnly.never_ready`). States come as near to it as we like, once raised in energy. So a record is as near to perfect as we like
and never perfect.
-/

namespace DimensionalUnification.MakingARecord

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open scoped ComplexConjugate ComplexOrder

noncomputable section

variable {d N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes}

/-- **Writing.** Each holder `q X` turns by as many steps as the mode `p X` stands at. -/
def write (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (θ : State) : State := shift N q (read N p θ) + θ

/-- And back. -/
def unwrite (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (θ : State) : State := -shift N q (read N p θ) + θ

theorem shift_other (hpq : ∀ X Y, p X ≠ q Y) (c : Fin d → ZMod N) (X : Fin d) : shift N q c (p X) = 0 :=
  extend_apply' _ _ _ fun ⟨Y, h⟩ => hpq X Y h.symm

theorem read_other (hpq : ∀ X Y, p X ≠ q Y) (c : Fin d → ZMod N) (θ : State) : read N p (shift N q c + θ) = read N p θ :=
  funext fun X => by simp only [WholeRecord.read, Pi.add_apply, shift_other hpq, zero_add]

theorem read_write (hpq : ∀ X Y, p X ≠ q Y) (θ : State) : read N p (write N p q θ) = read N p θ := read_other hpq _ θ

theorem read_unwrite (hpq : ∀ X Y, p X ≠ q Y) (θ : State) : read N p (unwrite N p q θ) = read N p θ :=
  funext fun X => by simp only [WholeRecord.read, unwrite, Pi.add_apply, Pi.neg_apply, shift_other hpq, neg_zero, zero_add]

theorem write_unwrite (hpq : ∀ X Y, p X ≠ q Y) (θ : State) : write N p q (unwrite N p q θ) = θ := by
  rw [write, read_unwrite hpq, unwrite, add_neg_cancel_left]

theorem unwrite_write (hpq : ∀ X Y, p X ≠ q Y) (θ : State) : unwrite N p q (write N p q θ) = θ := by
  rw [unwrite, read_write hpq, write, neg_add_cancel_left]

/-- The holders move on by what is read. -/
theorem holder_unwrite (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (θ : State) :
    read N q θ = read N p θ + read N q (unwrite N p q θ) := by
  conv_lhs => rw [← write_unwrite (N := N) hpq θ, write, read_shift hq, read_unwrite hpq]

theorem measurable_write : Measurable (write N p q) :=
  ((Measurable.of_discrete (f := shift N q)).comp (measurable_read p)).add measurable_id

theorem measurable_unwrite : Measurable (unwrite N p q) :=
  ((Measurable.of_discrete (f := fun c => -shift N q c)).comp (measurable_read p)).add measurable_id

/-- Writing as a change of the whole that can be taken back. -/
def change (N : ℕ) [NeZero N] (hpq : ∀ X Y, p X ≠ q Y) : State ≃ᵐ State where
  toFun := write N p q
  invFun := unwrite N p q
  left_inv := unwrite_write hpq
  right_inv := write_unwrite hpq
  measurable_toFun := measurable_write
  measurable_invFun := measurable_unwrite

/-- **Writing keeps the whole's measure.** -/
theorem measurePreserving_write (hpq : ∀ X Y, p X ≠ q Y) : MeasurePreserving (write N p q) haar haar := by
  refine ⟨measurable_write, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply measurable_write hA]
  have split : ∀ B : Set State, MeasurableSet B → haar B = ∑ c : Fin d → ZMod N, haar (B ∩ read N p ⁻¹' {c}) := fun B hB => by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion (fun a b hab => ?_) fun c => hB.inter (measurableSet_read p c)]
    · rw [← Set.inter_iUnion, ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, Set.inter_univ]
    · exact Set.disjoint_left.2 fun θ h1 h2 => hab (h1.2.symm.trans h2.2)
  rw [split _ (measurable_write hA), split A hA]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← measure_preimage_add haar (shift N q c) (A ∩ read N p ⁻¹' {c})]
  congr 1
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, read_other hpq]
  refine and_congr_left fun h => ?_
  rw [write, h]

theorem measurePreserving_unwrite (hpq : ∀ X Y, p X ≠ q Y) : MeasurePreserving (unwrite N p q) haar haar :=
  MeasurePreserving.symm (change N hpq) (measurePreserving_write hpq)

/-! ## The state afterwards -/

/-- **The whole's state after the record is made.** -/
def after (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (ψ : State → ℂ) : State → ℂ := fun θ => ψ (unwrite N p q θ)

variable {ψ : State → ℂ}

theorem after_undone (hpq : ∀ X Y, p X ≠ q Y) (ψ : State → ℂ) : (fun θ => after N p q ψ (write N p q θ)) = ψ :=
  funext fun θ => by rw [after, unwrite_write hpq]

theorem memLp_after (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar) : MemLp (after N p q ψ) 2 haar :=
  h.comp_measurePreserving (measurePreserving_unwrite hpq)

theorem setIntegral_after (hpq : ∀ X Y, p X ≠ q Y) (c : Fin d → ZMod N) :
    ∫ θ in read N p ⁻¹' {c}, Complex.normSq (after N p q ψ θ) ∂haar = ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar := by
  have m := (measurePreserving_unwrite (N := N) hpq).setIntegral_preimage_emb (change N hpq).symm.measurableEmbedding
    (fun θ => Complex.normSq (ψ θ)) (read N p ⁻¹' {c})
  rw [← m]
  congr 2
  ext θ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, read_unwrite hpq]

theorem after_unit (hpq : ∀ X Y, p X ≠ q Y) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    ∫ θ, Complex.normSq (after N p q ψ θ) ∂haar = 1 :=
  ((measurePreserving_unwrite (N := N) hpq).integral_comp (change N hpq).symm.measurableEmbedding
    fun θ => Complex.normSq (ψ θ)).trans h1

/-- **The holders are ready**: the state has nothing where a holder is not at its first step. -/
def Ready (N : ℕ) [NeZero N] (q : Fin d → Nat.Primes) (ψ : State → ℂ) : Prop := ∀ θ, read N q θ ≠ 0 → ψ θ = 0

/-- **Afterwards the holders agree with what they read.** -/
theorem after_agree (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (r : Ready N q ψ) {θ : State} (h : after N p q ψ θ ≠ 0) :
    read N q θ = read N p θ := by
  have h0 : read N q (unwrite N p q θ) = 0 := by_contra fun hne => h (r _ hne)
  rw [holder_unwrite hq hpq, h0, add_zero]

/-- What was read has not changed. -/
theorem weights_after (hpq : ∀ X Y, p X ≠ q Y) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    weights N p (after N p q ψ) (after_unit hpq h1) = weights N p ψ h1 := by
  simp only [weights, setIntegral_after hpq]

/-- **THEOREM** (a record is made). The view of the modes that were read has lost its interference. It is the record. -/
theorem written_view (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (r : Ready N q ψ) :
    view N p (memLp_after (N := N) hpq h) = diagonal fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq, view_diag hp _ (after_unit hpq h1), weights_after hpq h1]
  · rw [diagonal_apply_ne _ hab, view_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => ?_
    have hθ' : read N p θ = 0 := hθ
    by_contra hne
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hne
    have e : ∀ c, after N p q ψ (shift N p c + θ) ≠ 0 → read N q θ = c := fun c hc => by
      have := after_agree hq hpq r hc
      rwa [read_other (fun X Y => (hpq Y X).symm), read_shift hp, hθ', add_zero] at this
    exact hab ((e a ha).symm.trans (e b fun h0 => hb (by rw [h0, map_zero])))

/-- **THEOREM** (either side). The holders have the weights of what they read. -/
theorem holders_hold (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (r : Ready N q ψ) :
    weights N q (after N p q ψ) (after_unit hpq h1) = weights N p ψ h1 := by
  rw [← weights_after hpq h1]
  simp only [weights]
  congr 1
  funext c
  rw [← integral_indicator (measurableSet_read q c), ← integral_indicator (measurableSet_read p c)]
  congr 1
  funext θ
  by_cases h0 : after N p q ψ θ = 0
  · simp [Set.indicator, h0]
  · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, after_agree hq hpq r h0]

/-- The entropy of a view with no interference is that of its weights. -/
theorem entropy_diagonal {B : Type*} [Fintype B] [DecidableEq B] (P : ProbDist B) {ρ : Matrix B B ℂ} (h : ρ.IsHermitian)
    (e : ρ = diagonal fun i => ((P.prob i : ℝ) : ℂ)) : Cut.entropy h = shannonEntropy P := by
  have h1 := h.roots_charpoly_eq_eigenvalues
  have h2 : ρ.charpoly.roots = Multiset.map (fun i => ((P.prob i : ℝ) : ℂ)) Finset.univ.val := by
    rw [e, charpoly_diagonal, Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have h3 := congrArg (fun s : Multiset ℂ => (s.map fun z => z.re * Real.log z.re).sum) (h1.symm.trans h2)
  simp only [Multiset.map_map, comp_def, Complex.ofReal_re, Complex.coe_algebraMap] at h3
  rw [Cut.entropy, shannonEntropy]
  exact congrArg _ h3

/-- **The entropy of the view is now that of the record.** -/
theorem written_entropy (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (r : Ready N q ψ) :
    Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_after (N := N) hpq h))).isHermitian = shannonEntropy (weights N p ψ h1) :=
  entropy_diagonal _ _ (written_view hp hq hpq h h1 r)

/-- **THEOREM** (a holder must be made ready). If turning the holders by steps does not change the state, nothing is written. -/
theorem nothing_written (same : ∀ c θ, ψ (shift N q c + θ) = ψ θ) : after N p q ψ = ψ :=
  funext fun θ => by
    rw [after, ← same (read N p θ) (unwrite N p q θ), unwrite, add_neg_cancel_left]

/-! ## One record -/

/-- The holders are ready, and every other mode is undisturbed. -/
def blank (N : ℕ) [NeZero N] (q : Fin d → Nat.Primes) : State → ℂ :=
  (read N q ⁻¹' {0}).indicator fun _ => ((√((N : ℝ) ^ d) : ℝ) : ℂ)

theorem blank_ready : Ready N q (blank N q) := fun _ h => Set.indicator_of_notMem h _

theorem memLp_blank : MemLp (blank N q) 2 haar := (memLp_const _).indicator (measurableSet_read q 0).nullMeasurableSet

theorem share_both (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (c : Fin d → ZMod N) :
    haar.real (read N p ⁻¹' {c} ∩ read N q ⁻¹' {0}) = 1 / (N : ℝ) ^ (d + d) := by
  rw [← share (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩) (Fin.append c 0)]
  congr 1
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, WholeRecord.read, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]

theorem blank_unit (hq : Injective q) : ∫ θ, Complex.normSq (blank N q θ) ∂haar = 1 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have e : (fun θ => Complex.normSq (blank N q θ)) = (read N q ⁻¹' {0}).indicator fun _ => (N : ℝ) ^ d := by
    funext θ
    by_cases h : θ ∈ read N q ⁻¹' {0}
    · rw [blank, Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.normSq_ofReal, Real.mul_self_sqrt hN.le]
    · rw [blank, Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  rw [e, integral_indicator (measurableSet_read q 0), setIntegral_const, share hq, smul_eq_mul]
  field_simp

/-- **THEOREM** (one record, from the start). Before it is made the view has no entropy. Afterwards it has `d log N`. -/
theorem one_record (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) :
    Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_blank (N := N) (q := q)))).isHermitian = 0 ∧
      Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_after (N := N) hpq (memLp_blank (N := N) (q := q))))).isHermitian =
        d * Real.log N := by
  have hN : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have hv : ∀ a b, view N p (memLp_blank (N := N) (q := q)) a b = ((1 / (N : ℝ) ^ d : ℝ) : ℂ) := fun a b => by
    have e : ∀ θ, blank N q (shift N p a + θ) * conj (blank N q (shift N p b + θ)) =
        (read N q ⁻¹' {0}).indicator (fun _ => (((N : ℝ) ^ d : ℝ) : ℂ)) θ := fun θ => by
      have hr : ∀ c, (shift N p c + θ ∈ read N q ⁻¹' {0}) = (θ ∈ read N q ⁻¹' {0}) := fun c => by
        simp only [Set.mem_preimage, read_other fun X Y => (hpq Y X).symm]
      by_cases h : θ ∈ read N q ⁻¹' {0}
      · rw [blank, Set.indicator_of_mem ((hr a).mpr h), Set.indicator_of_mem ((hr b).mpr h), Set.indicator_of_mem h,
          Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hN.le]
      · rw [blank, Set.indicator_of_notMem (fun h' => h (hr a ▸ h')), Set.indicator_of_notMem h, zero_mul]
    rw [view_apply]
    simp only [e]
    rw [setIntegral_indicator (measurableSet_read q 0), setIntegral_const, share_both hp hq hpq, Complex.real_smul,
      ← Complex.ofReal_mul, pow_add]
    congr 1
    field_simp
  constructor
  · refine entropy_of_pure _ ?_
    ext a b
    change (view N p _ * view N p _) a b = view N p _ a b
    simp only [Matrix.mul_apply, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    push_cast
    field_simp
  · rw [written_entropy hp hq hpq memLp_blank (blank_unit hq) blank_ready, ← undisturbed (N := N) hp]
    congr 1
    have w : ∀ (P Q : ProbDist (Fin d → ZMod N)), P.prob = Q.prob → P = Q := fun P Q h => by cases P; cases Q; congr
    refine w _ _ (funext fun c => ?_)
    have h2 := view_diag hp (memLp_blank (N := N) (q := q)) (blank_unit hq) c
    rw [hv] at h2
    rw [← Complex.ofReal_injective h2]
    simp only [weights, map_one, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one, share hp]

end

end DimensionalUnification.MakingARecord

#print axioms DimensionalUnification.MakingARecord.measurePreserving_write
#print axioms DimensionalUnification.MakingARecord.after_undone
#print axioms DimensionalUnification.MakingARecord.written_view
#print axioms DimensionalUnification.MakingARecord.holders_hold
#print axioms DimensionalUnification.MakingARecord.nothing_written
#print axioms DimensionalUnification.MakingARecord.one_record
