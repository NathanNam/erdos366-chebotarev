import SK1526End
import BY78Mass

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


open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.SameGate (Separate level)
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Transcendence.Tensor Erdos366.CascadeGate Erdos366.BaseChange
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000

variable {β : Type}

theorem readMass1527 (u : Tree β Unit) (tag : β → Sector) (lab : labels tag u)
    (limit : ℝ) (h : Leaves (fun J _ => J.mass ≤ limit) u) :
    ∀ l, occurs l u → (tag l).mass ≤ limit := by
  induction u with
  | leaf I n =>
    intro x hx
    change n = x at hx
    subst x
    rw [← (show I = tag n from lab)]
    exact h
  | node _ _ _ _ ih il =>
    intro x hx
    exact Or.elim hx (ih lab.1 h.1 x) (il lab.2 h.2 x)

omit [IsGalois ℚ E] in
theorem layout1527 :
    ∃ t : Tree L Unit, Separate t ∧ (∀ x, occurs x t) ∧ level t = d.depth ∧
      ∀ᶠ G : ℕ in atTop, ∃ (u : Tree L Unit) (tag : L → Sector),
        Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector u) ∧
        depth u = depth t ∧ Ordered ambient u ∧
        Erdos366.ShadowAngles.Matches (Real.exp (-((Real.log G)^4))) t u ∧
        Separate u ∧ (∀ x, occurs x u) ∧ level u = d.depth ∧ labels tag u ∧
        (∀ x, Erdos366.SameGate.share u x = share d x) ∧
        (∀ x, (tag x).mass ≤ (rootSector u).mass) := by
  obtain ⟨t,sep,occ,eq⟩ := tree1526 d
  refine ⟨t,sep,occ,eq,?_⟩
  filter_upwards [Erdos366.ShadowAngles.realize (β := L) (depth t)] with G lay
  obtain ⟨u,c,hu,ord,match₀⟩ := lay t le_rfl
  obtain ⟨s,_,occ',depth'⟩ := Erdos366.SameGate.transport match₀ sep
  have present (x : L) := (occ' x).mpr (occ x)
  have lab := Erdos366.SameGate.tags s (Erdos366.SameGate.sectorOf u) (fun _ _ => rfl)
  have mass := Erdos366.LiteralGate.leaf_mass match₀ c
  refine ⟨u,_,c,hu,ord,match₀,s,present,depth'.trans eq,lab,?_,
    fun x => readMass1527 u _ lab _ mass x (present x)⟩
  intro x
  rw [Erdos366.SameGate.share,share,depth',eq,one_div]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.readMass1527
#print axioms Erdos366.Skeleton.Neutral.layout1527
