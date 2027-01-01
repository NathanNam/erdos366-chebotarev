import SK171Run
import SK1502End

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- Locate the largest interval of true cells containing a given cell.
Its right endpoint is the first index outside the interval. -/
theorem cellInterval1516 (N k : ℕ) (hk : k < N) (Q : ℕ → Prop) (hq : Q k) :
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

omit [IsGalois ℚ E] in
theorem runs1516 (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ)) :
    ∃ s : Finset Band,
      (∀ u : ℝ, 0 < u → (d.marked i.val l g u ↔ ∃ I ∈ s, u ∈ I)) ∧
      (∀ I ∈ s, d.mesh.z 0 ≤ I.lo ∧ I.hi ≤ d.mesh.z d.mesh.N) ∧
      ∀ I ∈ s, ∀ J ∈ s, I ≠ J → I.hi < J.lo ∨ J.hi < I.lo := by
  let Q := fun k : ℕ => d.marked i.val l g (d.mesh.z k)
  let K := {k : Fin d.mesh.N // Q k.val}
  have zero (m : ℕ) (hm : m ≤ d.mesh.N) : d.mesh.z 0 ≤ d.mesh.z m :=
    d.mesh.increasing.monotoneOn (Nat.zero_le _) hm (Nat.zero_le _)
  have top (m : ℕ) (hm : m ≤ d.mesh.N) : d.mesh.z m ≤ d.mesh.z d.mesh.N :=
    d.mesh.increasing.monotoneOn hm (le_refl d.mesh.N) hm
  have cell (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N)) :
      ∃ k : Fin d.mesh.N, (d.mesh.z k.val ≤ u ∧ u < d.mesh.z (k.val+1)) ∧
        (d.marked i.val l g u ↔ Q k.val) := by
    obtain ⟨k, hk⟩ := SlotEnergy.Window.located hu
    have hx : u ∈ Set.Ico (d.mesh.z k.val) (d.mesh.z (k.val+1)) := by
      simpa [SlotEnergy.Window.locate] using hk
    have he := (d.leafStep i.val l).on_cell g k.val k.isLt u hx
    refine ⟨k, hx, ?_⟩
    change d.marked i.val l g u ↔ d.marked i.val l g (d.mesh.z k.val)
    constructor <;> intro h <;> by_contra h' <;> simp [SlotEnergy.indicator, h, h'] at he
  choose a b ha hb hn active left right using fun k : K =>
    cellInterval1516 d.mesh.N k.val.val k.val.isLt Q k.property
  have hab (k : K) : a k < b k := (ha k).trans_lt (hb k)
  have han (k : K) : a k ≤ d.mesh.N := (hab k).le.trans (hn k)
  let F : K → Band := fun k =>
    ⟨d.mesh.z (a k), d.mesh.z (b k), d.mesh.positive.trans_le (zero _ (han k)),
      d.mesh.increasing (han k) (hn k) (hab k)⟩
  refine ⟨Finset.univ.image F, ?_, ?_, ?_⟩
  · intro u hu
    constructor
    · intro h
      have hx : u ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
        by_contra h'
        have he := (d.leafStep i.val l).off_grid g u hu h'
        simp [SlotEnergy.indicator, h] at he
      obtain ⟨k, hku, hk⟩ := cell u hx
      let t : K := ⟨k, hk.mp h⟩
      refine ⟨F t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
      · exact (d.mesh.increasing.monotoneOn (han t) k.isLt.le (ha t)).trans hku.1
      · exact hku.2.trans_le (d.mesh.increasing.monotoneOn k.isLt (hn t) (hb t))
    · rintro ⟨I, hi, huI⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
      change d.mesh.z (a t) ≤ u ∧ u < d.mesh.z (b t) at huI
      obtain ⟨k, hku, hk⟩ := cell u ⟨(zero _ (han t)).trans huI.1, huI.2.trans_le (top _ (hn t))⟩
      apply hk.mpr
      apply active t
      · by_contra! hh
        exact hku.2.not_ge ((d.mesh.increasing.monotoneOn k.isLt (han t) hh).trans huI.1)
      · by_contra! hh
        exact huI.2.not_ge ((d.mesh.increasing.monotoneOn (hn t) k.isLt.le hh).trans hku.1)
  · intro I hI
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨zero _ (han t), top _ (hn t)⟩
  · intro I hI J hJ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hJ
    intro hne
    by_cases h : b t < a s
    · exact Or.inl (d.mesh.increasing (hn t) (han s) h)
    by_cases h' : b s < a t
    · exact Or.inr (d.mesh.increasing (hn s) (han t) h')
    have eb : b t = b s := by
      rcases lt_trichotomy (b t) (b s) with e | e | e
      · exact (right t (e.trans_le (hn s)) (active s _ (le_of_not_gt h) e)).elim
      · exact e
      · exact (right s (e.trans_le (hn t)) (active t _ (le_of_not_gt h') e)).elim
    have ea : a t = a s := by
      rcases lt_trichotomy (a t) (a s) with e | e | e
      · exact (left s (by omega) (active t _ (by omega) (by omega))).elim
      · exact e
      · exact (left t (by omega) (active s _ (by omega) (by omega))).elim
    exact (hne (Band.ext (congrArg d.mesh.z ea) (congrArg d.mesh.z eb))).elim

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cellInterval1516
#print axioms Erdos366.Skeleton.Neutral.runs1516
