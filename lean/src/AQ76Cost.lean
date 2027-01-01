import AQ76Charge

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I B C D J K : Sector} {p q : Plan} {H S s Y Z : ℝ}
variable {F M : Law ι} {x y z : X → Vec ι}
variable {L : PriceModel} {b : Body L X}
def Charges (p q : Plan) (A : Env X) (J K : Sector) (v : X → Vec ι)
    (v' : Stage p X ι → Vec ι) (b : Body L X) (H S s : ℝ) :=
  let C₁ := attachPair p b v H s
  let C₂ := attachPair q C₁ v' H s
  let Γ := env q (env p A J ι) K ι
  let Δ := C₂.cost Γ - b.cost A - (fee p L J ι s + fee q L K ι s)
  let E := budget (Fintype.card ι) s H S
  C₁.Sep ∧ Holds C₁ (tap L 0 output) ∧ Holds C₁ (tap L 0 v') ∧
    C₂.Sep ∧ Γ.Typed K output ∧ Holds C₂ (tap L 0 output) ∧
    0 ≤ Δ ∧ Δ ≤ E ∧ ∀ c : Body L X,
      |((C₂ + pull q ι (pull p ι c)).cost Γ - C₂.cost Γ) - ((b+c).cost A - b.cost A)| ≤ E

theorem two_cost (hp : Ready p I J Y S H) (hq : Ready q I K Z S H)
    (hH : 0 ≤ H) (hs : 0 ≤ s) (hS : 1 ≤ S)
    (l : B ≤ I) (r : C ≤ I) (d : D ≤ I)
    (tx : A.Typed B x) (ty : A.Typed C y) (tz : A.Typed D z)
    (hb : b.Sep) (hx : Holds b (tap L 0 x)) (hy : Holds b (tap L 0 y))
    (hz : Holds b (tap L 0 z))
    (hv : ∀ a, Bound Y (product F x y a)) (hu : ∀ a, Bound Z (feed p M z a)) :
    Charges p q A J K (product F x y) (feed p M z) b H S s := by
  obtain ⟨t,h⟩ := literal l r (fun a u => F a u) tx ty hx hy
  obtain ⟨b₁,t₁,h₁,m₁,n₁,e₁⟩ := paid hp hH hs hS hb t h hv
  obtain ⟨t',h'⟩ := literal (retained hp) d (fun a u => M a u) t₁
    (carry_typed p J tz) h₁ (preserve z hz)
  obtain ⟨b₂,t₂,h₂,m₂,n₂,e₂⟩ := paid hq hH hs hS b₁ t' h' hu
  unfold product feed
  refine ⟨b₁,h₁,h',b₂,t₂,h₂,?_,?_,?_⟩
  · linarith only [m₁,m₂]
  · unfold budget
    unfold allowance at n₁ n₂
    linarith only [n₁,n₂]
  · intro c
    obtain ⟨u₁,v₁⟩ := abs_le.mp (e₁ c)
    obtain ⟨u₂,v₂⟩ := abs_le.mp (e₂ (pull p ι c))
    unfold budget
    unfold allowance at u₁ u₂ v₁ v₂
    exact abs_le.mpr ⟨by linarith only [u₁,u₂], by linarith only [v₁,v₂]⟩

end
end Erdos366.CascadeGate
