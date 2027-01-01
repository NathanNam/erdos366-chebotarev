import SK1764Layout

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


open Erdos366.PacketFamily Erdos366.TwoCuts Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
variable {R : Type} [Ring R]
    {K X Y ι β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S : ℝ} {x : K → β → X → Vec ι}
    {t : Tree β Unit} {a₀ : K → β → ℝ} {f : Vec ι ≃+ R}

theorem buildAll1764 (E : Type) [Field E] [NumberField E] (f : Vec ι ≃+ R)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t)
    (hx : ∀ a, Inputs A (x a) (a₀ a) t) (s : Finset K) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y)
      (j : Y → X) (b : Family Y) (z : K → Y → Vec ι),
      BuiltOn E A f I S H t x a₀ s B j b z ∧ uniform1764 j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,_,_,_,_,_,Erdos366.PacketFamily.start E A f I S H t x a₀,fun _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨Y,fy,ny,B,j,b,z,w,u⟩ := ih
    obtain ⟨Z,fz,nz,C,p,v,r,h,w'⟩ := add_packet w hS hH ht ha (hx a)
    exact ⟨Z,fz,nz,C,_,_,_,w',compose1764 u (layout1764 h)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.buildAll1764
