import AP76Body

namespace Erdos366.Nested
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {I U J K V : Sector} {P Q : Plane} {d e H s Y S : ℝ} {r q : ℕ}
variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
  {A : Env X} {L : PriceModel} {b : Body L X} {x : X → ι → ℤ}

def allowance (k : ℕ) (s H S : ℝ) := 8*k*(s*H)*S*Real.exp (-S)

theorem net_pair (h : I.Bisect U K) (k : U.Bisect J V)
    (a : Sites Y S H r I U K P d) (b' : Sites (Y+S) S H q U J V Q e)
    (hH : 0 ≤ H) (hs : 0 ≤ s) (hS : 1 ≤ S)
    (hb : b.Sep) (tx : A.Typed I x) (hx : Holds b (tap L 0 x))
    (hv : ∀ w i, ((x w i).natAbs : ℝ) ≤ Real.exp Y) :
    let C := build b x r q P Q d e H s
    let Γ := scene A U K J V ι r q
    let Δ := C.cost Γ - b.cost A - pricePair L U K J V ι r q d e s
    0 ≤ Δ ∧ Δ ≤ allowance (Fintype.card ι) s H S := by
  obtain ⟨hm,hu,hd,_,_,hw⟩ := a
  obtain ⟨hm',_,he,_,_,hw'⟩ := b'
  obtain ⟨hc,ty,hy,_⟩ := cut_structure hb tx hx U K r d P H s
  have h₁ := net_cost h hd hH hs hS hm hw hb tx hx hv
  have h₂ := net_cost k he hH hs hS hm' hw' hc ty hy (keep_bound hu)
  have ha : allowance (Fintype.card ι) s H S =
      errorBound (Fintype.card ι) s H S + errorBound (Fintype.card ι) s H S := by
    unfold allowance errorBound
    ring
  dsimp only [build,scene,pricePair] at h₁ h₂ ⊢
  constructor
  · linarith only [h₁.1,h₂.1]
  · rw [ha]
    linarith only [h₁.2,h₂.2]

/-- Both total changes lie in the same interval with the same two seeds. -/
theorem perturb_pair (h : I.Bisect U K) (k : U.Bisect J V)
    (a : Sites Y S H r I U K P d) (b' : Sites (Y+S) S H q U J V Q e)
    (hH : 0 ≤ H) (hs : 0 ≤ s) (hS : 1 ≤ S)
    (hb : b.Sep) (tx : A.Typed I x) (hx : Holds b (tap L 0 x))
    (hv : ∀ w i, ((x w i).natAbs : ℝ) ≤ Real.exp Y) (c : Body L X) :
    let C := build b x r q P Q d e H s
    let Γ := scene A U K J V ι r q
    |((C + (c.comap Prod.fst).comap Prod.fst).cost Γ - C.cost Γ) -
      ((b+c).cost A - b.cost A)| ≤ allowance (Fintype.card ι) s H S := by
  have m := net_pair h k a b' hH hs hS hb tx hx hv
  have n := net_pair h k a b' hH hs hS (hb.add_right c) tx (hx.right _) hv
  dsimp only at m n ⊢
  rw [commute] at n
  exact abs_le.mpr ⟨by linarith only [m.2,n.1],by linarith only [m.1,n.2]⟩

end
end Erdos366.Nested
