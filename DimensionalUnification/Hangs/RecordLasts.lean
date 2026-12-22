import DimensionalUnification.Hangs.MakingARecord
import DimensionalUnification.Hangs.Levels

/-!
# Why a record lasts

`MakingARecord` writes by a reversible change of the whole, so the writing can be undone. This file says what that takes: every holder
has to be got back. While one holder is left alone, the record stands, whatever is done to all the other modes of the whole.

* `view_mix`: take any state of the whole, and any view that leaves out the modes `q`. The view is a sum with one term for each reading of
  `q`. Terms with different readings of `q` do not interfere in it.
* `lasts`: let a record be made and let any reversible change of the whole follow that leaves the holders `q` alone. It may turn, mix
  or unwrite everything else, and the modes that were read as well. Every view without `q` is still such a sum, and its terms have
  the weights of the record.
* `room_for_more`: whatever finite set of modes is worked on, the whole has holders outside it. So no finite reach is enough to be sure
  of undoing a record. A finite whole could be reached in full.

* `mem_reach`, `reach_of_level`: energy sets the reach. One quantum of the mode `p` is `log p`, so a level with energy at most `E` winds
  round no prime above `e^E`. Whoever has the energy `E` reaches those primes, which are finitely many.
* `lasts_beyond`: so a record held in modes above `e^E` stands against every reversible change made within the reach of `E`, and there
  are always such modes (`holders_beyond`).

So a record is not kept by a law that runs one way. It is kept by what is out of reach, and the infinite whole always has more of that.
That copies in many places make a record firm is Zurek's account of decoherence. Here it is an exact statement about the prime modes.

**What is taken.** That a mode is touched only by whoever can pay for one quantum of it. **Not shown.** That a given record does come
to be held above `e^E`: the writing into such modes has to be paid for as well, by whatever drives it, and that is open. `HorizonReach`
says what this means at a horizon. `lasts` and `lasts_beyond` start from holders that are exactly ready, which is a limit when energy is
never negative (`ForwardOnly`).
-/

namespace DimensionalUnification.RecordLasts

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open DimensionalUnification.MakingARecord
open scoped ComplexConjugate

noncomputable section

variable {d e N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes} {v : Fin e → Nat.Primes}

/-- The part of a state in which the modes `q` stand at `c`. -/
def term (N : ℕ) [NeZero N] (q : Fin d → Nat.Primes) (φ : State → ℂ) (c : Fin d → ZMod N) : State → ℂ :=
  (read N q ⁻¹' {c}).indicator φ

theorem memLp_term {φ : State → ℂ} (h : MemLp φ 2 haar) (c : Fin d → ZMod N) : MemLp (term N q φ c) 2 haar :=
  h.indicator (measurableSet_read q c).nullMeasurableSet

theorem read_apart (hv : ∀ X Y, v X ≠ q Y) (a : Fin e → ZMod N) (θ : State) : read N q (shift N v a + θ) = read N q θ :=
  funext fun Y => by
    have : shift N v a (q Y) = 0 := extend_apply' _ _ _ fun ⟨X, h⟩ => hv X Y h
    simp only [WholeRecord.read, Pi.add_apply, this, zero_add]

/-- **THEOREM** (no interference through what is left out). A view without the modes `q` is the sum of what it would be for each
reading of `q`. -/
theorem view_mix (hv : ∀ X Y, v X ≠ q Y) {φ : State → ℂ} (h : MemLp φ 2 haar) :
    view N v h = ∑ c : Fin d → ZMod N, view N v (memLp_term (N := N) (q := q) h c) := by
  ext a b
  have hm : ∀ {φ : State → ℂ}, MemLp φ 2 haar → ∀ a, MemLp (fun θ => φ (shift N v a + θ)) 2 haar := fun h a =>
    h.comp_measurePreserving (measurePreserving_add_left haar (shift N v a))
  rw [Matrix.sum_apply]
  simp only [view_apply]
  have hi : ∀ c ∈ (Finset.univ : Finset (Fin d → ZMod N)), Integrable
      (fun θ => term N q φ c (shift N v a + θ) * conj (term N q φ c (shift N v b + θ))) (haar.restrict (read N v ⁻¹' {0})) :=
    fun c _ => ((hm (memLp_term h c) a).integrable_mul (hm (memLp_term h c) b).star).integrableOn
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change _ = ∑ c, term N q φ c (shift N v a + θ) * conj (term N q φ c (shift N v b + θ))
  rw [Finset.sum_eq_single (read N q θ)]
  · have hr : ∀ a, shift N v a + θ ∈ read N q ⁻¹' {read N q θ} := fun a => read_apart hv a θ
    rw [term, Set.indicator_of_mem (hr a), Set.indicator_of_mem (hr b)]
  · intro c _ hc
    have hr : shift N v a + θ ∉ read N q ⁻¹' {c} := fun h' => hc (h'.symm.trans (read_apart hv a θ))
    rw [term, Set.indicator_of_notMem hr, zero_mul]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- What is done to other modes does not change what the holders hold. -/
theorem weight_kept {φ : State → ℂ} (V : State ≃ᵐ State) (hV : MeasurePreserving V haar haar) (alone : ∀ θ X, V θ (q X) = θ (q X))
    (c : Fin d → ZMod N) : ∫ θ, Complex.normSq (term N q (fun θ => φ (V θ)) c θ) ∂haar =
      ∫ θ in read N q ⁻¹' {c}, Complex.normSq (φ θ) ∂haar := by
  have m := hV.setIntegral_preimage_emb V.measurableEmbedding (fun θ => Complex.normSq (φ θ)) (read N q ⁻¹' {c})
  have hs : V ⁻¹' (read N q ⁻¹' {c}) = read N q ⁻¹' {c} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, WholeRecord.read, alone]
  rw [hs] at m
  rw [← m, ← integral_indicator (measurableSet_read q c)]
  congr 1
  funext θ
  by_cases h : θ ∈ read N q ⁻¹' {c}
  · rw [term, Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [term, Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]

/-- **THEOREM** (a record lasts while one holder is left alone). A record of the modes `p` is made in the holders `q`. Then any reversible
change `V` of the whole follows that does not touch `q`. Every view without `q` is still a sum over the readings of the record, with no
interference between them, and with the record's weights. -/
theorem lasts (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) {ψ : State → ℂ} (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (r : Ready N q ψ) (V : State ≃ᵐ State) (hV : MeasurePreserving V haar haar)
    (alone : ∀ θ X, V θ (q X) = θ (q X)) (hv : ∀ X Y, v X ≠ q Y) :
    let later : MemLp (fun θ => after N p q ψ (V θ)) 2 haar := (memLp_after (N := N) hpq h).comp_measurePreserving hV
    view N v later = ∑ c : Fin d → ZMod N, view N v (memLp_term (N := N) (q := q) later c) ∧
      ∀ c, ∫ θ, Complex.normSq (term N q (fun θ => after N p q ψ (V θ)) c θ) ∂haar = (weights N p ψ h1).prob c := by
  refine ⟨view_mix hv _, fun c => ?_⟩
  rw [weight_kept V hV alone, ← holders_hold hq hpq h1 r]
  rfl

/-- **The whole always has holders out of reach** of any finite set of modes. -/
theorem room_for_more (reach : Finset Nat.Primes) (d : ℕ) : ∃ q : Fin d → Nat.Primes, Injective q ∧ ∀ X, q X ∉ reach := by
  have : Infinite {x : Nat.Primes // x ∉ reach} := (reach.finite_toSet.infinite_compl).to_subtype
  let f := Infinite.natEmbedding {x : Nat.Primes // x ∉ reach}
  exact ⟨fun X => (f X).1, fun X Y h => Fin.val_injective (f.injective (Subtype.ext h)), fun X => (f X).2⟩

/-! ## Energy sets the reach -/

/-- The modes with a quantum of energy at most `E`. -/
def reach (E : ℝ) : Finset Nat.Primes := (MostHeld.states E).subtype Nat.Prime

theorem mem_reach {E : ℝ} {p : Nat.Primes} : p ∈ reach E ↔ Real.log (p : ℕ) ≤ E := by
  have h : p ∈ reach E ↔ (p : ℕ) ∈ MostHeld.states E := Finset.mem_subtype
  rw [h, MostHeld.mem_states, and_iff_right p.2.pos]

/-- A level with energy at most `E` winds round no mode outside the reach of `E`. -/
theorem reach_of_level {E : ℝ} {n : ℕ} (hn : n ∈ MostHeld.states E) : Levels.primesOf n ⊆ reach E := fun p hp => by
  obtain ⟨hpos, hE⟩ := MostHeld.mem_states.1 hn
  rw [Levels.mem_primesOf] at hp
  exact mem_reach.2 ((Real.log_le_log (Nat.cast_pos.2 p.2.pos) (Nat.cast_le.2 (Nat.le_of_mem_primeFactors hp))).trans hE)

/-- There are always holders beyond the reach of `E`. -/
theorem holders_beyond (E : ℝ) (d : ℕ) : ∃ q : Fin d → Nat.Primes, Injective q ∧ ∀ X, E < Real.log (q X : ℕ) :=
  let ⟨q, hq, h⟩ := room_for_more (reach E) d
  ⟨q, hq, fun X => not_le.1 fun hle => h X (mem_reach.2 hle)⟩

/-- **THEOREM** (a record beyond reach lasts). Let the holders `q` each cost more than `E`. Then no reversible change made within the reach
of `E` brings back any interference between the readings of the record, in any view without `q`, and it does not change their weights. -/
theorem lasts_beyond {E : ℝ} (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (far : ∀ X, E < Real.log (q X : ℕ)) {ψ : State → ℂ}
    (h : MemLp ψ 2 haar) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (r : Ready N q ψ) (V : State ≃ᵐ State)
    (hV : MeasurePreserving V haar haar) (within : ∀ θ m, m ∉ reach E → V θ m = θ m) (hv : ∀ X Y, v X ≠ q Y) :
    let later : MemLp (fun θ => after N p q ψ (V θ)) 2 haar := (memLp_after (N := N) hpq h).comp_measurePreserving hV
    view N v later = ∑ c : Fin d → ZMod N, view N v (memLp_term (N := N) (q := q) later c) ∧
      ∀ c, ∫ θ, Complex.normSq (term N q (fun θ => after N p q ψ (V θ)) c θ) ∂haar = (weights N p ψ h1).prob c :=
  lasts hq hpq h h1 r V hV (fun θ X => within θ _ fun hm => absurd (mem_reach.1 hm) (not_le.2 (far X))) hv

end

end DimensionalUnification.RecordLasts

#print axioms DimensionalUnification.RecordLasts.view_mix
#print axioms DimensionalUnification.RecordLasts.lasts
#print axioms DimensionalUnification.RecordLasts.room_for_more
#print axioms DimensionalUnification.RecordLasts.lasts_beyond
