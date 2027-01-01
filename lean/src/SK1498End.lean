import SK1498Block
import SK1498Timing
import SK1498Prime
import SK1498Fiber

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

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493 d G cap))

variable (x₀ : Move1493 d G cap) (hx : (x₀::t).length < G)
  (q : Array1497 d p₀ t W) (r : Array1497 d p₀ (x₀::t) W)

def vacant1498 (hx : (x₀::t).length < G) : Fin (G-1) :=
  ⟨t.length,by simp only [List.length_cons] at hx; omega⟩

def depth1498 (a : Array1497 d p₀ t W) (h : Fin (Count d) → ℝ)
    (z : Fin a.p.A × Alphabet d) : ℝ :=
  a.p.floor z.1 + h ((reserveOrder187 d).symm z.2)

omit [IsGalois ℚ E] in
theorem matched1498 (hx : (x₀::t).length < G) :
    let j := vacant1498 d t x₀ hx
    let D := Part1498 (Alphabet d) j
    let U := reorder1498 d x₀.M
    let g := within1498 j (grid1498 d t) U
    ∃ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × D)
      (f : Fin r.p.A × Alphabet d ≃ Alphabet d × D),
      (∀ z, (e z).1 = q.word z.1 j) ∧ (∀ z, (f z).1 = z.2) ∧
      (∀ i, depth1498 d p₀ t q x₀.h (e.symm i) =
        depth1498 d p₀ (x₀::t) r 0 (f.symm i)) ∧
      reads1498 (XZ d (prime1498 d p₀ t q).p) x₀.M (reserveOrder187 d).symm e g ∧
      reads1498 (XZ d (prime1498 d p₀ (x₀::t) r).p) (reserveRows187 d) (reserveOrder187 d).symm f g := by
  intro j D U g
  obtain ⟨hj,hu,hs⟩ := pastInsert1497 (1 : Matrix (Alphabet d) (Alphabet d) (𝓞 E))
    (fun m : Move1493 d G cap => reorder1498 d m.M) t x₀
  obtain ⟨e,he,h₀⟩ := fiber1498 q.word j (grid1498 d t) U hj
  obtain ⟨f,hf,h₁⟩ := after1498 r.word j (grid1498 d t) (grid1498 d (x₀::t)) U hu
    (fun i hi => hs i.val (fun h => hi (Fin.ext h)))
  refine ⟨e,f,fun z => (he z).1,fun z => (hf z).1,?_,?_,?_⟩
  · intro i
    obtain ⟨hz,hm,ht⟩ := pastInsert1497 (0 : Alphabet d → ℝ)
      (fun x : Move1493 d G cap => x.h ∘ (reserveOrder187 d).symm) t x₀
    have h := timing1498 q.word r.word j e f he hf (levels1497 d t) (levels1497 d (x₀::t))
      (x₀.h ∘ (reserveOrder187 d).symm) hz hm
      (fun k hk => ht k.val (fun h => hk (Fin.ext h))) i
    simp only [depth1498,q.top,r.top,Pi.zero_apply,add_zero,add_assoc]
    exact congrArg ((G:ℝ)^6 + ·) h
  · exact block1498 _ _ _ _ _ h₀
  · rw [← orderIdentity1498 d] at h₁
    exact block1498 _ _ _ _ _ h₁

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vacant1498
#print axioms Erdos366.Skeleton.Neutral.depth1498
#print axioms Erdos366.Skeleton.Neutral.matched1498
