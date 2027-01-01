import SK923End
import SK921End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise Sensor WindowPrice PowerPrice
variable {I D X : Type} [Fintype D] [DecidableEq D] [Fintype X] {N : ℕ}
    {bs : List (Link I D)} {e : D → I} (p l : ℕ → D → ℝ) (α : ℝ)
    (x : ℕ → X → D → ℂ)
set_option maxHeartbeats 4700000
set_option maxRecDepth 32000

theorem chain924 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hlen : bs.length = N)
    (h₀ : ∀ i, 0 < p 0 i) (hn : ∀ i, 0 < p N i) (hi : Function.Injective (l 0))
    (hl : ∀ j : Fin bs.length, ∀ t i, (bs.get j).L t i ≠ 0 → l j.val i ≤ l j.val t)
    (ho : ∀ j : Fin bs.length, ∀ i, (bs.get j).l i = l (j.val+1) i)
    (hL : ∀ j : Fin bs.length, ∀ i, 0 < ((bs.get j).L i i).re ∧
      (((bs.get j).L i i).re : ℂ) = (bs.get j).L i i)
    (hU : ∀ j : Fin bs.length, ∀ i, 0 < ((bs.get j).U i i).re ∧
      (((bs.get j).U i i).re : ℂ) = (bs.get j).U i i) :
    ∃ W : Plan692 I D N, W.bs = bs ∧ W.e = e ∧ W.l = l 0 ∧ W.p = p N ∧ W.μ = 0 ∧
      (∀ i, (exp (W.ρ (W.e i)) : ℂ) =
        (exp (middle923 p α i) : ℂ) * inlet (tail W.p) W.bs i i) ∧
      net923 p α x W.labels W.ρ =
        (∑ i, p N i) * (1-eulerMascheroniConstant)/2 + (∑ i, p 0 i)*exp (-2*α)/2 +
        ∑ j : Fin bs.length, (tax807 (p j.val) (p (j.val+1)) (bs.get j) +
          charge746 (bs.get j) (x j.rev.val)) := by
  subst N
  have ht := tail743 (l:=l bs.length) hn
  obtain ⟨ρ,ha,ho₀,hc,hx,hy⟩ := radius921 l (middle923 p α) hb ht.1 ht.2.1 hl ho ht.2.2
    (fun a ha => by obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha; exact hL j)
    (fun a ha => by obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha; exact hU j)
  let W : Plan692 I D bs.length := ⟨bs,rfl,e,hb,ρ,p bs.length,0,l 0,fun i => (hn i).le,ha,hi,ho₀⟩
  exact ⟨W,rfl,rfl,rfl,rfl,rfl,hc,exact923 p α x hb h₀ hn hx hy⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain924
