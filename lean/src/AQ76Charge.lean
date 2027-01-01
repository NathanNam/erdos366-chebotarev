import AQ76Data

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

def attachPair (p : Plan) (b : Body L X) (v : X → Vec ι) (H s : ℝ) :=
  build b v p.r p.q p.p₁ p.p₂ p.d₁ p.d₂ H s

def fee (p : Plan) (L : PriceModel) (J : Sector) (ι : Type)
    [Fintype ι] [DecidableEq ι] (s : ℝ) :=
  pricePair L p.mid p.drop₁ J p.drop₂ ι p.r p.q p.d₁ p.d₂ s

def pull (p : Plan) (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : Body L X) : Body L (Stage p X ι) := (c.comap Prod.fst).comap Prod.fst

def budget (k : ℕ) (s H S : ℝ) := 16*k*(s*H)*S*Real.exp (-S)

theorem paid (hp : Ready p I J Y S H) (hH : 0 ≤ H) (hs : 0 ≤ s) (hS : 1 ≤ S)
    (hb : b.Sep) (tx : A.Typed I x) (hx : Holds b (tap L 0 x))
    (hv : ∀ a, Bound Y (x a)) :
    let C := attachPair p b x H s
    let Γ := env p A J ι
    let Δ := C.cost Γ - b.cost A - fee p L J ι s
    C.Sep ∧ Γ.Typed J output ∧ Holds C (tap L 0 output) ∧
      0 ≤ Δ ∧ Δ ≤ allowance (Fintype.card ι) s H S ∧ ∀ c : Body L X,
       |((C + pull p ι c).cost Γ - C.cost Γ) -
         ((b+c).cost A - b.cost A)| ≤ allowance (Fintype.card ι) s H S := by
  obtain ⟨h₁,_,_,_,_,h₂,h₃⟩ := typed_floors hb tx hx p.mid p.drop₁ J p.drop₂
    p.r p.q p.p₁ p.p₂ p.d₁ p.d₂ H s
  obtain ⟨m,n,a,d⟩ := hp
  obtain ⟨h₄,h₅⟩ := net_pair m n a d hH hs hS hb tx hx hv
  exact ⟨h₁,h₂,h₃,h₄,h₅,perturb_pair m n a d hH hs hS hb tx hx hv⟩

end
end Erdos366.CascadeGate
