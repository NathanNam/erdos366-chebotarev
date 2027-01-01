import SK1516End
import SK141Jets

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


omit [IsGalois ℚ E] in
theorem covering1792 (i : ↥d.positiveMass) (g : Gal(E/ℚ)) (a b : ℕ)
    (hr : markRun d g a b) (p : Plan d G) (hc : currentBands d p)
    (l : L) (hm : d.marked i.val l g (d.mesh.z a)) :
    ∃ J : Band, (l,g,J) ∈ p.current i ∧ J.lo ≤ d.mesh.z a ∧ d.mesh.z b ≤ J.hi := by
  obtain ⟨cover, gap⟩ := hc i l g
  have ha : a ≤ d.mesh.N := hr.1.le.trans hr.2.1
  have zero : d.mesh.z 0 ≤ d.mesh.z a :=
    d.mesh.increasing.monotoneOn (Nat.zero_le _) ha (Nat.zero_le _)
  obtain ⟨J,hJ,mem⟩ := (cover _ (d.mesh.positive.trans_le zero)).mp hm
  refine ⟨J,hJ,mem.1,?_⟩
  by_contra! early
  have inside : J.hi ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) :=
    ⟨zero.trans mem.2.le, early.trans_le
      (d.mesh.increasing.monotoneOn hr.2.1 (le_refl d.mesh.N) hr.2.1)⟩
  obtain ⟨k, hk⟩ := SlotEnergy.Window.located inside
  have hx : J.hi ∈ Set.Ico (d.mesh.z k.val) (d.mesh.z (k.val+1)) := by
    simpa [SlotEnergy.Window.locate] using hk
  have ak : a ≤ k.val := by
    by_contra! h
    exact hx.2.not_ge ((d.mesh.increasing.monotoneOn k.isLt ha h).trans mem.2.le)
  have kb : k.val < b := by
    by_contra! h
    exact early.not_ge ((d.mesh.increasing.monotoneOn hr.2.1 k.isLt.le h).trans hx.1)
  have active := (hr.2.2.1 k.val ak kb i l).mp hm
  have atEdge : d.marked i.val l g J.hi := by
    have he := (d.leafStep i.val l).on_cell g k.val k.isLt J.hi hx
    by_contra inactive
    simp [SlotEnergy.indicator,active,inactive] at he
  obtain ⟨K,hK,hk'⟩ := (cover _ (J.pos.trans J.lt)).mp atEdge
  have ne : J ≠ K := by
    rintro rfl
    exact lt_irrefl _ hk'.2
  rcases gap J K hJ hK ne with e | e
  · exact e.not_ge hk'.1
  · exact e.not_ge (J.lt.trans hk'.2).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.covering1792
