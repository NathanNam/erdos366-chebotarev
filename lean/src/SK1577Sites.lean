import SK1511End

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Real Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 14500
variable {k e : ℕ} (B : Board L E G k e) (t : Fin (lengthOf B) → ℝ)
  (picks : Picks G) {C : ℝ}

abbrev extra1577 := Fin G × Fin (pool1510 B k).length

def extraRaw1577 (a : extra1577 B) := filler1510 B a.1 ((pool1510 B k).get a.2)

omit [IsGalois ℚ E] [Fintype L] in
theorem extraMem1577 (a : extra1577 B) : extraRaw1577 B a ∈ commonFills1510 B a.1 := by
  exact List.mem_map.mpr ⟨_,List.get_mem (pool1510 B k) a.2,rfl⟩

omit [IsGalois ℚ E] [Fintype L] in
theorem extraUnique1577 :
    Function.Injective (fun a : extra1577 B => (extraRaw1577 B a).1) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  have h : a = b := by
    have g := congrArg (owner G (budget B.J B.P e k)) he
    change owner G _ (mark _ a _) = owner G _ (mark _ b _) at g
    simpa only [owner_mark] using g
  subst b
  have m := distinct_slots B.all B.he a ((mem1510 B k _).mp (List.get_mem (pool1510 B k) x))
    ((mem1510 B k _).mp (List.get_mem (pool1510 B k) y)) he
  exact Prod.ext rfl (List.nodup_iff_injective_get.mp (nodup1510 B k le_rfl) m)

omit [IsGalois ℚ E] [Fintype L] in
theorem extraOther1577 (a : Fin G) (j : Fin (G^2)) (b : extra1577 B) :
    candidate (budget B.J B.P e k) a j ≠ (extraRaw1577 B b).1 := by
  intro he
  have hb := fillsOwner1511 B b.1 j _ (extraMem1577 B b)
  have eq : a = b.1 := by
    rw [←hb.1,←he]
    exact (owner_mark _ _ _).symm
  exact (ne_of_lt hb.2) (eq ▸ he)

omit [IsGalois ℚ E] [Fintype L] in
theorem extraLocal1577 (hc : 1 ≤ C) (cap : Caps B C) (b : extra1577 B) :
    Local G (extraRaw1577 B b).2 := by
  let signs : Signs G k := fun _ => 0
  let picks : Picks G := fun a => ⟨0,Nat.pow_pos (Nat.zero_lt_of_lt a.isLt)⟩
  exact (oldFacts1511 B b.1 signs picks hc cap _ (List.mem_append.mpr (.inr (extraMem1577 B b)))).1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra1577
#print axioms Erdos366.Skeleton.Neutral.extraRaw1577
#print axioms Erdos366.Skeleton.Neutral.extraMem1577
#print axioms Erdos366.Skeleton.Neutral.extraUnique1577
#print axioms Erdos366.Skeleton.Neutral.extraOther1577
#print axioms Erdos366.Skeleton.Neutral.extraLocal1577
