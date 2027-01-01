import SK1161End
import SK1161Feasible
import SK1161Window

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


open Finset WindowPrice Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

variable (a : Plan d G) (sys : WindowPrice.System E) (p : PairData181)

/-- A witness already in the original class suffices, at every tolerance. -/
theorem verdict1161 :
    (oneBill1157 d p a sys ↔ groupedAt175 d a sys) ∧
    (oneBill1158 d p a sys ↔ groupedAt175 d a sys) := by
  have back : groupedAt175 d a sys → oneBill1157 d p a sys := by
    intro hg B hB J iJ W I H V hw he T T' F hF η hη
    have hg' := hg B hB J W I H V hw he F hF
    obtain ⟨c,q,u,hs⟩ := feasible1161 (K:=E) p a.κ₀
    obtain ⟨t,ht,ht'⟩ := shrink1161 F (sys.C.cost T) (fun v => (sys.W v a.κ₀).cost T)
      (dues1157 a.κ₀ W I) (fun v _ => zeroScale1161 d a sys B hB W I H v) c q u η hη
    exact ⟨t*c,fun v => t*q v,t*u,⟨0,fun _ => t,fun _ => c,fun _ => q,fun _ => u,
      fun _ => ht,fun _ => hs,by simp,by simp,by simp⟩,ht'.trans (add_le_add hg' le_rfl)⟩
  exact ⟨⟨fromBill1157 d p a sys,back⟩,
    ⟨fromBill1158 d p a sys,fun hg => preserves1158 d p a sys (back hg)⟩⟩

/-- Quantifiers exactly on the same eventual sequence. -/
theorem selected1161 (q : ∀ G, Plan d G) :
    ((∀ᶠ G in atTop, oneBill1157 d p (q G) sys) ↔
      ∀ᶠ G in atTop, groupedAt175 d (q G) sys) ∧
    ((∀ᶠ G in atTop, oneBill1158 d p (q G) sys) ↔
      ∀ᶠ G in atTop, groupedAt175 d (q G) sys) := by
  constructor
  · exact eventually_congr (Eventually.of_forall fun G => (verdict1161 d (q G) sys p).1)
  exact eventually_congr (Eventually.of_forall fun G => (verdict1161 d (q G) sys p).2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.verdict1161
#print axioms Erdos366.Skeleton.Neutral.selected1161
