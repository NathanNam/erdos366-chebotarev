import SK1689Fill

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Real Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000
omit [IsGalois ℚ E]
variable {k e : ℕ} (B : Board L E G k e) (u : Fin (lengthOf B) → ℝ)
    (picks : Picks G) (m : Fin G) {C κ : ℝ} (hc : 1 ≤ C) (cb : Caps B C) (hκ : 0 < κ)

abbrev before1694 := (used1689 G m.val × Fin d.mesh.N) ⊕ filled1689 B (m.val+1)
abbrev now1694 (G : ℕ) := Fin (G^2) × Fin d.mesh.N

def left1694 (i : used1689 G m.val) : Fin G := ⟨i.val.val, i.val.isLt.trans_le (Nat.sub_le _ _)⟩

def older1694 : before1694 d B m → Band :=
  panel1569 d (magnify1579 d B u (left1694 m) (picks ∘ left1694 m) (κ:=κ))
    (pos1579 d B u (left1694 m) (picks ∘ left1694 m) hκ)
    (fun i => auxiliary1579 B u hc cb hκ i.val)

def newer1694 (κ : ℝ) (hκ : 0 < κ) : now1694 d G → Band :=
  band1568 d (magnify1579 d B u (fun _ : Fin (G^2) => m) id (κ:=κ))
    (pos1579 d B u (fun _ : Fin (G^2) => m) id hκ)

def site1694 : before1694 d B m ⊕ now1694 d G → Fin (lengthOf B) :=
  Sum.elim (Sum.elim (fun x => primary1579 B (left1694 m) (picks ∘ left1694 m) x.1)
    (fun y => (extraRaw1577 B y.val).1))
    (fun z => primary1579 B (fun _ : Fin (G^2) => m) id z.1)

theorem slot1694 (hw : 2 * span1518 d ≤ (G:ℝ)) :
    ∀ i, ∀ x ∈ Sum.elim (older1694 d B u picks m hc cb hκ) (newer1694 d B u m κ hκ) i,
      |log x + log κ - u (site1694 d B picks m i)| ≤ (G:ℝ)/2 := by
  have l := box1579 d B u (left1694 m) (picks ∘ left1694 m) hc cb hκ hw
  have r := box1579 d B u (fun _ : Fin (G^2) => m) id hc cb hκ hw
  rintro ((a|b)|c)
  · exact l (.inl a)
  · exact l (.inr b.val)
  · exact r (.inl c)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.before1694
#print axioms Erdos366.Skeleton.Neutral.now1694
#print axioms Erdos366.Skeleton.Neutral.left1694
#print axioms Erdos366.Skeleton.Neutral.older1694
#print axioms Erdos366.Skeleton.Neutral.newer1694
#print axioms Erdos366.Skeleton.Neutral.site1694
#print axioms Erdos366.Skeleton.Neutral.slot1694
