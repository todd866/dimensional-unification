import DimensionalUnification.Hangs.SharedEvent

/-!
# Ticks as beats: where a prime registration shares its separations (premises 0, 5, 6, 25)

`t` labels the whole's reversible history, not a clock. Test: can `S6b.SeparationsShared` come from
the prime events? Two distinct primes align exactly at every `kτ`, `τ = 2π/(log q − log p)`
(`signal_eq_iff`). Three ways to read a direction's tick from them; the first two fail.

* **The tick is the phase the holders share** at successive beats, `w = signal p τ`, the `k`-th
  being `w^k` (`beat_phase`). Then `w^T ≠ 1` for every `T > 0` (`beat_phase_never_closes`: at `Tτ`
  both primes would stand at the fold's phase, `no_two_return`), so `w` is no root of unity and
  `S6b.Separates w L T` fails for every `L ≥ 2`, `T > 0`. The relative phase at a beat is `1`, a
  primitive `L`-th root only for `L = 1`. No count closes at `T = L ≥ 2`.
* **The tick is one event, counted** (`count`, from the fold `t = 0`, premise 5), read modulo a
  resolution `T` (`beatRecord`). Closing at `T` is then put in by hand: it is the missing input of
  the first reading. **Read at one label for the whole record**, the slots are locked. Slots are
  pairs of legs (`ThreeSlots`) and their beats are differences of logs, so a
  triangle of legs `1, p, q` has `f Z = f X + f Y` (`log q = log p + (log q − log p)`). Then
  `count Z − count X − count Y ∈ {0, 1}` at every label (`locked`), and `triangle_not_shared`:
  no nonempty set of combinations the counts reach shares its separations once `T ≥ 4`.
  `r + 2 • axis Z` is never reached. Two holders and the record have three beats, the triangle's,
  so three directions on distinct beats of one registration, read at one label, are locked
  (directions repeating a beat have equal or opposite counts; not proved here).
* **Each slot at its own label** (`SharedEvent`'s READING, `ownRecord`). Every nonzero beat reaches
  every count at an exact alignment (`count_at`), whatever relation the beats satisfy, so the
  record reaches every combination (`own_labels_reach_all`). If every reached combination is
  written, the separations are shared (`own_labels_shared`).

`SeparationsShared` moves one slot at a time, so it already needs `SharedEvent`'s READING: one label
moves every count together. At one label, "an exact alignment is written" does not help: the
failure holds for every subset of what the counts reach. At own labels it is what is needed.

**NAMED IDENTIFICATIONS**: `beatRecord` (one label: direction `X`'s phase is its events since the
fold, modulo `T`) and `ownRecord` (the same, each slot at its own label). **What `SeparationsShared`
rests on** (`own_labels_shared`): `SharedEvent`'s READING, "reached, therefore written", and one
resolution `T` for every slot. The second is close to `all_written`'s conclusion, so the assumption
is moved, not removed; the gain is that `SharedEvent`'s READING carries it, as it carries the three
slots. No independence of frequencies and no density is needed.
Trivial: `beat_phase` (`exp` of a multiple), `step_is_event` (`signal_eq_iff`), `locked` (floors).
Numerals in hypotheses: `2 ≤ L`, `4 ≤ T`, `2π` (one turn).
-/

namespace DimensionalUnification.BeatTicks

open Complex Finset DimensionalUnification.S6b DimensionalUnification.PrimePairs
  DimensionalUnification.PrimeMixtures

/-- The holders' shared phase at the `k`-th beat is the `k`-th power of the first. -/
theorem beat_phase (p q k : ℕ) :
    signal p (k * (2 * Real.pi / (Real.log q - Real.log p))) =
      signal p (2 * Real.pi / (Real.log q - Real.log p)) ^ k := by
  rw [signal, signal, ← exp_nat_mul]; congr 1; push_cast; ring

/-- **THEOREM** (the shared phase never closes). For distinct primes, `w^T ≠ 1` for `T > 0`, so
`w` separates no direction of extent `L ≥ 2` by any count. -/
theorem beat_phase_never_closes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let w := signal p (2 * Real.pi / (Real.log q - Real.log p))
    (∀ T : ℕ, 0 < T → w ^ T ≠ 1) ∧ ∀ L T : ℕ, 2 ≤ L → 0 < T → ¬ Separates w L T := by
  intro w
  have hl := log_ne hp hq hpq
  have close : ∀ T : ℕ, 0 < T → w ^ T ≠ 1 := fun T hT h => by
    set s := (T : ℝ) * (2 * Real.pi / (Real.log q - Real.log p))
    have hs : s ≠ 0 := mul_ne_zero (by exact_mod_cast hT.ne') (div_ne_zero (by positivity) hl)
    have h1 : signal 1 s = 1 := by simp [signal]
    have hb : signal p s = signal q s :=
      signal_eq_iff.2 ⟨T, by simp only [s]; field_simp; norm_cast⟩
    have hps : signal p s = 1 := (beat_phase p q T).trans h
    exact no_two_return hp hq hpq hs (hps.trans h1.symm) (hb.symm.trans (hps.trans h1.symm))
  refine ⟨close, fun L T hL hT hsep => ?_⟩
  have h := hsep 1 one_pos (by omega)
  rw [pow_one, geom_sum_eq (by simpa using close 1 one_pos), div_eq_zero_iff, sub_eq_zero,
    sub_eq_zero] at h
  exact h.elim (close T hT) (by simpa using close 1 one_pos)

/-- Events of a progression of frequency `f` since the fold (`t = 0`). -/
noncomputable def count (f t : ℝ) : ℤ := ⌊t * f / (2 * Real.pi)⌋

/-- **THEOREM**. Each value `k` of the count of the beat of legs `a`, `b` is reached at an exact
alignment of the two legs. -/
theorem step_is_event {a b : ℕ} (h : Real.log b - Real.log a ≠ 0) (k : ℤ) :
    signal a (2 * Real.pi * k / (Real.log b - Real.log a)) =
        signal b (2 * Real.pi * k / (Real.log b - Real.log a)) ∧
      count (Real.log b - Real.log a) (2 * Real.pi * k / (Real.log b - Real.log a)) = k := by
  have ht : 2 * Real.pi * k / (Real.log b - Real.log a) * (Real.log b - Real.log a) =
      2 * Real.pi * k := by field_simp
  refine ⟨signal_eq_iff.2 ⟨k, ht⟩, ?_⟩
  rw [count, ht, show 2 * Real.pi * k / (2 * Real.pi) = (k : ℝ) by field_simp, Int.floor_intCast]

/-- **NAMED IDENTIFICATION**. Direction `X`'s phase at `t`: its events since the fold, mod `T`. -/
noncomputable def beatRecord {d : ℕ} (T : ℕ) [NeZero T] (f : Fin d → ℝ) (t : ℝ) :
    Phase (fun _ : Fin d => T) := fun X => (count (f X) t : ZMod T)

/-- **THEOREM** (locked). If `f Z = f X + f Y`, the counts differ from additive by `0` or `1`. -/
theorem locked {fX fY fZ : ℝ} (hf : fZ = fX + fY) (t : ℝ) :
    0 ≤ count fZ t - count fX t - count fY t ∧ count fZ t - count fX t - count fY t ≤ 1 := by
  have e : t * fZ / (2 * Real.pi) = t * fX / (2 * Real.pi) + t * fY / (2 * Real.pi) := by
    rw [hf]; ring
  have h1 := Int.floor_le (t * fX / (2 * Real.pi))
  have h2 := Int.floor_le (t * fY / (2 * Real.pi))
  have h3 := Int.lt_floor_add_one (t * fX / (2 * Real.pi))
  have h4 := Int.lt_floor_add_one (t * fY / (2 * Real.pi))
  have lo : count fX t + count fY t ≤ count fZ t :=
    Int.le_floor.2 (by rw [e]; push_cast; unfold count; linarith)
  have hi : count fZ t < count fX t + count fY t + 2 :=
    Int.floor_lt.2 (by rw [e]; push_cast; unfold count; linarith)
  omega

/-- **THEOREM** (separations not shared). Three directions carried by a triangle of beats,
`f Z = f X + f Y`, resolution `T ≥ 4`: no nonempty set of reached combinations shares its
separations. -/
theorem triangle_not_shared {d T : ℕ} [NeZero T] (hT : 4 ≤ T) {f : Fin d → ℝ} {X Y Z : Fin d}
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hf : f Z = f X + f Y) {S : Set (Phase (fun _ : Fin d => T))}
    (hS : S ⊆ Set.range (beatRecord T f)) (hne : S.Nonempty) : ¬ SeparationsShared S T := by
  intro hsh
  obtain ⟨r, hr⟩ := hne
  obtain ⟨t, ht⟩ := hS (hsh r hr Z 2 (by norm_num) (by omega)).1.1
  obtain ⟨s, rfl⟩ := hS hr
  have ev : ∀ W, (count (f W) t : ZMod T) = count (f W) s + if W = Z then 2 else 0 := fun W => by
    have := congrFun ht W
    by_cases hW : W = Z
    · subst hW; simpa [beatRecord, axis] using this
    · simpa [beatRecord, axis, hW] using this
  have hz : (((count (f Z) t - count (f X) t - count (f Y) t) -
      (count (f Z) s - count (f X) s - count (f Y) s) - 2 : ℤ) : ZMod T) = 0 := by
    push_cast; rw [ev Z, ev X, ev Y]; simp [hXZ, hYZ]
  have hd := dvd_neg.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ T).1 hz)
  have l1 := locked hf t; have l2 := locked hf s
  have := Int.le_of_dvd (by omega) hd
  omega

/-- **NAMED IDENTIFICATION** (`SharedEvent`'s READING): each slot read at its own label. -/
noncomputable def ownRecord {d : ℕ} (T : ℕ) [NeZero T] (f : Fin d → ℝ) (t : Fin d → ℝ) :
    Phase (fun _ : Fin d => T) := fun X => (count (f X) (t X) : ZMod T)

/-- A nonzero beat reaches every count, at the exact alignment `2πk/f`. -/
theorem count_at {f : ℝ} (hf : f ≠ 0) (k : ℤ) : count f (2 * Real.pi * k / f) = k := by
  unfold count
  rw [show 2 * Real.pi * k / f * f / (2 * Real.pi) = k by field_simp]
  exact Int.floor_intCast k

/-- **THEOREM** (own labels: every combination reached). With each slot at its own label and every
beat nonzero, the record reaches every combination, whatever relation the beats satisfy. -/
theorem own_labels_reach_all {d T : ℕ} [NeZero T] {f : Fin d → ℝ} (hf : ∀ X, f X ≠ 0) :
    Set.range (ownRecord T f) = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ⟨fun X => 2 * Real.pi * ((c X).val : ℤ) / f X, ?_⟩
  funext X
  simp only [ownRecord, count_at (hf X)]
  push_cast
  exact ZMod.natCast_zmod_val (c X)

/-- **THEOREM** (own labels: separations shared). If every reached combination is written, the
record's separations are shared. Inputs: `SharedEvent`'s READING (`ownRecord`), "reached, therefore
written" (`S` is the reached set), and one resolution `T` for every slot. -/
theorem own_labels_shared {d T : ℕ} [NeZero T] {f : Fin d → ℝ} (hf : ∀ X, f X ≠ 0) :
    SeparationsShared (Set.range (ownRecord T f)) T := by
  rw [own_labels_reach_all hf]
  intro r _ X m hm hmT
  refine ⟨⟨trivial, X, m, hmT, rfl⟩, ⟨trivial, X, T - m, by omega, ?_⟩⟩
  have hT : (T : ℕ) • axis (fun _ : Fin d => T) X = 0 := by
    funext Y; by_cases hY : Y = X
    · subst hY; simp [axis]
    · simp [axis, hY]
  rw [add_assoc, ← add_smul, Nat.add_sub_cancel' hmT.le, hT, add_zero]

/-- **THEOREM** (witness). Holders `2`, `3` and the record (mode `1`): directions the returns of
`2`, `3` and their beat, each step an exact alignment; at `T = 8` the separations are not shared. -/
theorem witness :
    let f : Fin 3 → ℝ := ![Real.log 2 - Real.log 1, Real.log 3 - Real.log 1,
      Real.log 3 - Real.log 2]
    (∀ k : ℤ, signal 1 (2 * Real.pi * k / f 0) = signal 2 (2 * Real.pi * k / f 0) ∧
      signal 1 (2 * Real.pi * k / f 1) = signal 3 (2 * Real.pi * k / f 1) ∧
      signal 2 (2 * Real.pi * k / f 2) = signal 3 (2 * Real.pi * k / f 2)) ∧
      f 1 = f 0 + f 2 ∧ ¬ SeparationsShared (Set.range (beatRecord 8 f)) 8 := by
  intro f
  have h12 : Real.log ((2 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ) ≠ 0 := by
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h13 : Real.log ((3 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ) ≠ 0 := by
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have h23 := log_ne Nat.prime_two Nat.prime_three (by norm_num)
  have hf : f 1 = f 0 + f 2 := by simp [f]
  refine ⟨fun k => ⟨by simpa [f] using (step_is_event h12 k).1,
    by simpa [f] using (step_is_event h13 k).1, by simpa [f] using (step_is_event h23 k).1⟩, hf,
    triangle_not_shared (by norm_num) (X := 0) (Y := 2) (Z := 1) (by decide) (by decide) hf
      subset_rfl ⟨_, 0, rfl⟩⟩

end DimensionalUnification.BeatTicks

#print axioms DimensionalUnification.BeatTicks.beat_phase_never_closes
#print axioms DimensionalUnification.BeatTicks.step_is_event
#print axioms DimensionalUnification.BeatTicks.locked
#print axioms DimensionalUnification.BeatTicks.triangle_not_shared
#print axioms DimensionalUnification.BeatTicks.witness
#print axioms DimensionalUnification.BeatTicks.own_labels_reach_all
#print axioms DimensionalUnification.BeatTicks.own_labels_shared
