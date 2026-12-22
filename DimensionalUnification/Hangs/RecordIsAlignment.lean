import DimensionalUnification.Hangs.WhatWrites
import DimensionalUnification.Hangs.Levels

/-!
# A record is an alignment

`WhatWrites` compares two ways of writing. `write` turns a holder by the step that a mode stands at, which takes a jump. `cwrite` turns
it by the phase itself, which is smooth and is an automorphism of the whole. After `cwrite` the holder's step may be one off. This file
shows that this does not matter: the record is made all the same, exactly. No jump is needed.

* `Aligned`: wherever the state is not zero, each holder's phase is within one step of the phase of the mode it holds, up to a fixed turn.
* `aligned_view`: **alignment is enough.** The view of the modes that are held has no interference between any two steps. It is the
  record, with the Born weights.
* `history_keeps`: the whole's own history keeps an alignment. The fixed turn drifts, and nothing else changes. So a record that is
  there stays, with no one keeping it.
* `cwrite_aligned`, `smooth_record`: from ready holders the smooth turn gives an alignment, and so a record. `smooth_one_record`: from
  undisturbed modes, the entropy of the view goes from `0` to `d log N`, as with `write`.
* `quantum_cwrite`: in terms of levels, the smooth turn takes each quantum of the holder `q` to one of the composite mode `p q`.

**What this says about making.** `cwrite` is a relabelling: it takes the whole's history to a free history in which the holder is the mode
`p q` (`WhatWrites.cwrite_flow`). So one and the same state holds no record of `p` when `q` is counted as the separate mode, and a full
record when `p q` is. Whether there is a record depends on which modes are counted as separate parts, and the whole has no such
division of its own (premise 17: "no central clock, so no separate parts").

**What picks the parts.** Not the history: it keeps every alignment and makes none. If energy is never negative, the primes are the parts
(`ForwardOnly.parts_are_primes`), and `p q` is not one. An exact alignment is then a limit that the whole comes near and does not reach
(`ForwardOnly.never_aligned`).
-/

namespace DimensionalUnification.RecordIsAlignment

open MeasureTheory Matrix Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open DimensionalUnification.MakingARecord DimensionalUnification.WhatWrites
open scoped ComplexConjugate ComplexOrder

noncomputable section

variable {d N : ℕ} [NeZero N] {p q : Fin d → Nat.Primes} {ψ : State → ℂ}

/-- **The holders `q` are aligned with the modes `p`**, up to the fixed turns `s` and to within one step. -/
def Aligned (N : ℕ) [NeZero N] (p q : Fin d → Nat.Primes) (s : Fin d → ModePhase) (ψ : State → ℂ) : Prop :=
  ∀ θ, ψ θ ≠ 0 → ∀ X, step N (θ (q X) - θ (p X) - s X) = 0

/-- **THEOREM** (alignment is a record). If holders are aligned with the modes `p`, the view of `p` is the record of `p`. -/
theorem aligned_view (hp : Injective p) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) {s : Fin d → ModePhase} (al : Aligned N p q s ψ) :
    view N p h = diagonal fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [diagonal_apply_eq, view_diag hp h h1]
  · rw [diagonal_apply_ne _ hab, view_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ => ?_
    by_contra hne
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hne
    -- the reading is fixed by where the holder is
    have e : ∀ c, ψ (shift N p c + θ) ≠ 0 → ∀ X, step N (θ (q X) - θ (p X) - s X) = c X := fun c hc X => by
      have h0 := al _ hc X
      have hq0 : shift N p c (q X) = 0 := extend_apply' _ _ _ fun ⟨Y, h⟩ => hpq Y X h
      have hp0 : shift N p c (p X) = turn (c X) := hp.extend_apply _ _ _
      rw [Pi.add_apply, Pi.add_apply, hq0, hp0] at h0
      have h2 := step_turn (c X) (0 + θ (q X) - (turn (c X) + θ (p X)) - s X)
      rw [h0, add_zero] at h2
      rw [← h2]
      congr 1
      abel
    exact hab (funext fun X => (e a ha X).symm.trans (e b (fun h0 => hb (by rw [h0, map_zero])) X))

theorem drift {G : Type*} [AddCommGroup G] (a b s u v : G) : a - b - (s + (u - v)) = -u + a - (-v + b) - s := by abel

/-- **The history keeps an alignment.** Only the fixed turn drifts. -/
theorem history_keeps {s : Fin d → ModePhase} (al : Aligned N p q s ψ) (t : ℝ) :
    Aligned N p q (fun X => s X + (flow t (q X) - flow t (p X))) (fun θ => ψ (-flow t + θ)) := fun θ hθ X => by
  have h := al _ hθ X
  simp only [Pi.add_apply, Pi.neg_apply] at h
  rw [← h, drift]

/-- The state after the smooth turn. -/
def smooth (p q : Fin d → Nat.Primes) (ψ : State → ℂ) : State → ℂ := fun θ => ψ (cunwrite p q θ)

/-- **From ready holders the smooth turn gives an alignment.** -/
theorem cwrite_aligned (hq : Injective q) (r : Ready N q ψ) : Aligned N p q 0 (smooth p q ψ) := fun θ hθ X => by
  have h0 : read N q (cunwrite p q θ) = 0 := by_contra fun hne => hθ (r _ hne)
  have h1 := congrFun h0 X
  simp only [WholeRecord.read, cunwrite, Pi.add_apply, Pi.neg_apply, hq.extend_apply, Pi.zero_apply] at h1
  rw [← h1, Pi.zero_apply]
  congr 1
  abel

/-- The smooth turn as a change that can be taken back. -/
def turnBack (hpq : ∀ X Y, p X ≠ q Y) : State ≃ᵐ State := (cwriteEquiv hpq).toHomeomorph.symm.toMeasurableEquiv

theorem measurePreserving_turnBack (hpq : ∀ X Y, p X ≠ q Y) : MeasurePreserving (turnBack hpq) haar haar :=
  MeasurePreserving.symm (cwriteEquiv hpq).toHomeomorph.toMeasurableEquiv (measurePreserving_cwrite hpq)

theorem memLp_smooth (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar) : MemLp (smooth p q ψ) 2 haar :=
  h.comp_measurePreserving (measurePreserving_turnBack hpq)

theorem smooth_unit (hpq : ∀ X Y, p X ≠ q Y) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    ∫ θ, Complex.normSq (smooth p q ψ θ) ∂haar = 1 :=
  ((measurePreserving_turnBack hpq).integral_comp (turnBack hpq).measurableEmbedding fun θ => Complex.normSq (ψ θ)).trans h1

/-- What is read has not changed. -/
theorem weights_smooth (hpq : ∀ X Y, p X ≠ q Y) (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    weights N p (smooth p q ψ) (smooth_unit hpq h1) = weights N p ψ h1 := by
  simp only [weights]
  congr 1
  funext c
  have m := (measurePreserving_turnBack hpq).setIntegral_preimage_emb (turnBack hpq).measurableEmbedding
    (fun θ => Complex.normSq (ψ θ)) (read N p ⁻¹' {c})
  have hs : turnBack hpq ⁻¹' (read N p ⁻¹' {c}) = read N p ⁻¹' {c} := by
    ext θ
    change read N p (cunwrite p q θ) = c ↔ read N p θ = c
    simp only [funext_iff, WholeRecord.read, cunwrite_read hpq]
  rw [hs] at m
  exact m

/-- **THEOREM** (no jump is needed). From ready holders the smooth turn makes the record. -/
theorem smooth_record (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (h : MemLp ψ 2 haar)
    (h1 : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) (r : Ready N q ψ) :
    view N p (memLp_smooth hpq h) = diagonal fun c => (((weights N p ψ h1).prob c : ℝ) : ℂ) := by
  rw [aligned_view hp hpq _ (smooth_unit hpq h1) (cwrite_aligned hq r), weights_smooth hpq h1]

/-- **THEOREM** (one record, smoothly). Before the turn the view has no entropy. Afterwards it has `d log N`. -/
theorem smooth_one_record (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) :
    Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_blank (N := N) (q := q)))).isHermitian = 0 ∧
      Cut.entropy (Cut.seen_posSemidef (wave N p (memLp_smooth hpq (memLp_blank (N := N) (q := q))))).isHermitian =
        d * Real.log N := by
  obtain ⟨before, later⟩ := one_record (N := N) hp hq hpq
  refine ⟨before, ?_⟩
  rw [← later, written_entropy hp hq hpq memLp_blank (blank_unit hq) blank_ready]
  exact entropy_diagonal _ _ (smooth_record hp hq hpq memLp_blank (blank_unit hq) blank_ready)

/-- The level of one quantum of the mode `r` is its phase. -/
theorem level_prime (r : Nat.Primes) (θ : State) : Levels.level r θ = fourier 1 (θ r) := by
  have hs : Levels.primesOf r ⊆ {r} := fun x hx => by
    rw [Levels.mem_primesOf, r.2.primeFactors, Finset.mem_singleton] at hx
    exact Finset.mem_singleton.2 (Subtype.ext hx)
  rw [Levels.level_eq hs, Finset.prod_singleton, r.2.factorization_self, Nat.cast_one]

/-- **Each quantum of the holder becomes one of the composite mode.** -/
theorem quantum_cwrite (hq : Injective q) (X : Fin d) (θ : State) :
    Levels.level (q X) (cwrite p q θ) = Levels.level (p X * q X) θ := by
  rw [Levels.level_mul (p X).2.ne_zero (q X).2.ne_zero, level_prime, level_prime, level_prime, cwrite, Pi.add_apply,
    hq.extend_apply, Levels.fourier_add_point]

end

end DimensionalUnification.RecordIsAlignment

#print axioms DimensionalUnification.RecordIsAlignment.aligned_view
#print axioms DimensionalUnification.RecordIsAlignment.history_keeps
#print axioms DimensionalUnification.RecordIsAlignment.smooth_record
#print axioms DimensionalUnification.RecordIsAlignment.smooth_one_record
#print axioms DimensionalUnification.RecordIsAlignment.quantum_cwrite
