import SK171Tiles

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

/-- Locate the largest interval of true cells containing a given cell.
Its right endpoint is the first index outside the interval. -/
private theorem cellInterval (N k : ℕ) (hk : k < N) (Q : ℕ → Prop) (hq : Q k) :
    ∃ a b : ℕ, a ≤ k ∧ k < b ∧ b ≤ N ∧
        (∀ t, a ≤ t → t < b → Q t) ∧
        (0 < a → ¬ Q (a - 1)) ∧ (b < N → ¬ Q b) := by
  let A := (Finset.range (k + 1)).filter fun a => a = 0 ∨ ¬ Q (a - 1)
  let B := (Finset.range (N + 1)).filter fun b => k < b ∧ (b = N ∨ ¬ Q b)
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), Or.inl rfl⟩⟩
  have hB : B.Nonempty := ⟨N, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), hk, Or.inl rfl⟩⟩
  let a := A.max' hA
  let b := B.min' hB
  obtain ⟨ma, la⟩ := Finset.mem_filter.mp (show a ∈ A from A.max'_mem hA)
  obtain ⟨mb, kb, rb⟩ := Finset.mem_filter.mp (show b ∈ B from B.min'_mem hB)
  have ak := Nat.le_of_lt_succ (Finset.mem_range.mp ma)
  have bn := Nat.le_of_lt_succ (Finset.mem_range.mp mb)
  refine ⟨a, b, ak, kb, bn, ?_, fun h => la.resolve_left (Nat.ne_of_gt h),
    fun h => rb.resolve_left (Nat.ne_of_lt h)⟩
  intro t hat htb
  rcases lt_trichotomy t k with ht | ht | ht
  · by_contra h
    have mem : t + 1 ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_lt_succ ht), Or.inr h⟩
    exact (Nat.not_lt_of_ge hat) (show t + 1 ≤ a from Finset.le_max' A _ mem)
  · exact ht.symm ▸ hq
  · by_contra h
    have tn : t < N := htb.trans_le bn
    have mem : t ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt tn), ht, Or.inr h⟩
    exact (Nat.not_lt_of_ge (show b ≤ t from Finset.min'_le B _ mem)) htb

variable (i : ↥d.positiveMass)

omit [IsGalois ℚ E] in
/-- Every positive tile lies inside one supplied maximal run of the full
marking vector, with the same letter, automorphism and jet count. -/
theorem tileRun (p' : Nat.Primes) (j : PriorTile d i) :
    ∃ r : LiveRun d, r.val.2.2.2 = i ∧ r.val.1 = tileAut d i j ∧
      runOrder d r = tileOrder d i j ∧ (tileBands d i p').active j ⊆ runBand d r := by
  let g := j.val.1
  let k := j.val.2.val
  have hk : k < d.mesh.N := j.val.2.isLt
  obtain ⟨a, b, hak, hkb, hbn, inside, left, right⟩ :=
    cellInterval _ k hk (sameMarks d g k) (fun _ _ => Iff.rfl)
  have hab : a < b := hak.trans_lt hkb
  have han : a ≤ d.mesh.N := hab.le.trans hbn
  have hka := inside a (le_refl _) hab
  have hr : markRun d g a b :=
    ⟨hab, hbn,
     fun t hat htb u l => (hka u l).symm.trans (inside t hat htb u l),
     fun h hs => left h (fun u l => (hka u l).trans (hs u l)),
     fun h hs => right h (fun u l => (hka u l).trans (hs u l))⟩
  have hc : counts d.marked i.val g (d.mesh.z a) = tileOrder d i j := by
    change counts d.marked i.val g (d.mesh.z a) = counts d.marked i.val g (d.mesh.z k)
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold SlotEnergy.indicator
    simp only [hka i l]
  have hp : 0 < counts d.marked i.val g (d.mesh.z a) := hc.symm ▸ j.property
  let r : LiveRun d :=
    ⟨(g, ⟨a, Nat.lt_succ_of_le han⟩, ⟨b, Nat.lt_succ_of_le hbn⟩, i), hr, hp⟩
  refine ⟨r, rfl, rfl, hc, ?_⟩
  intro t ht
  change d.mesh.z k ≤ t ∧ t < d.mesh.z (k + 1) at ht
  exact ⟨(d.mesh.increasing.monotoneOn han hk.le hak).trans ht.1,
    ht.2.le.trans (d.mesh.increasing.monotoneOn hk hbn hkb)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tileRun
