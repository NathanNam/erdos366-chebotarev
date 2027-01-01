import SK1497Fields
import SK1497Swap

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) {cap : ℝ}
  (t : List (Move1493 d G cap))

omit [IsGalois ℚ E] in
theorem stepRotation1497 (x : Move1493 d G cap) (hx : (x::t).length < G) {W : ℝ}
    (a : Array1497 d p₀ t W) (b : Array1497 d p₀ (x::t) W) :
    rotated1493 d p₀ pr (asFactors1497 d p₀ pr t a) (asFactors1497 d p₀ pr (x::t) b)
      x.M x.h := by
  let j : Fin (G-1) := ⟨t.length,by simp only [List.length_cons] at hx; omega⟩
  obtain ⟨e,he⟩ := swap1497 b.word a.word j
  let o := (reserveOrder187 d).symm
  obtain ⟨hz,hn,hc⟩ := pastInsert1497 (0 : Alphabet d → ℝ)
    (fun m : Move1493 d G cap => m.h ∘ o) t x
  obtain ⟨hw,hm,hp⟩ := pastInsert1497 (untouched1493 (G:=G) d p₀)
    (fun m : Move1493 d G cap => selectedWidth187 d p₀ G m.M ∘ o) t x
  refine ⟨e.trans (Equiv.prodCongr (Equiv.refl _) o),?_,?_⟩
  · intro z
    have ht := he (levels1497 d (x::t)) (levels1497 d t) 0 (x.h ∘ o)
      hn hz (fun i hi => hc i.val (fun h => hi (Fin.ext h))) z
    simp only [Pi.zero_apply,add_zero,Function.comp_apply] at ht
    change b.p.floor z.1 = a.p.floor (e z).1 + x.h (o (e z).2)
    erw [b.top z.1,a.top (e z).1,add_assoc,ht]
  · intro l z
    have ht := he (prices1497 d p₀ (x::t)) (prices1497 d p₀ t)
      (untouched1493 (G:=G) d p₀) (selectedWidth187 d p₀ G x.M ∘ o)
      hm hw (fun i hi => hp i.val (fun h => hi (Fin.ext h))) z
    change commonWidth187 E pr l b.word W (prices1497 d p₀ (x::t)) z.1 +
        untouched1493 (G:=G) d p₀ z.2 =
      commonWidth187 E pr l a.word W (prices1497 d p₀ t) (e z).1 +
        selectedWidth187 d p₀ G x.M (o (e z).2)
    unfold commonWidth187
    rw [add_assoc,add_assoc,ht]
    rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stepRotation1497
