import SK1500Joint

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


variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

omit [IsGalois ℚ E] in
theorem localToPlan1500 (hx : (x₀::t).length < G) :
    let j := vacant1498 d t x₀ hx
    let D := Part1498 (Alphabet d) j
    let g := within1498 j (grid1498 d t) (reorder1498 d x₀.M)
    let a := asFactors1497 d p₀ pr t (prime1498 d p₀ t q)
    let b := asFactors1497 d p₀ pr (x₀::t) (prime1498 d p₀ (x₀::t) r)
    ∃ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × D)
      (f : Fin r.p.A × Alphabet d ≃ Alphabet d × D)
      (u : Alphabet d × D → ℝ),
      (∀ z, (e z).1 = q.word z.1 j) ∧ (∀ z, (f z).1 = z.2) ∧
      (∀ z, u z = depth1498 d p₀ t q x₀.h (e.symm z) ∧
        u z = depth1498 d p₀ (x₀::t) r 0 (f.symm z)) ∧
      ∀ {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D₀ m s k : ℕ),
      (∀ l : Fin (G^40), ∀ i : Alphabet d,
        close1495 lab C D₀ m s k G
          (tensorBill1500 d p₀ t q sys pr e g u (l.val+1) i)
          (tensorBill1500 d p₀ (x₀::t) r sys pr f g u (l.val+1) i)) →
        priced1495 d sys pr a b x₀.M x₀.h lab C D₀ m s k := by
  intro j D g a b
  obtain ⟨e,f,u,he,hf,hu,h⟩ := twoPrices1500 d p₀ t x₀ q r sys pr hx
  refine ⟨e,f,u,he,hf,hu,?_⟩
  intro v lab C D₀ m s k hj l
  exact ⟨_,_,_,hj l,(h (l.val+1)).1,(h (l.val+1)).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localToPlan1500
