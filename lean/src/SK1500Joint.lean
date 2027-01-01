import SK1500Normal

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

def tensorBill1500 {J : Type} [Fintype J]
    (e : Fin q.p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
    (u : Alphabet d × J → ℝ) (l : ℕ) (i : Alphabet d) :=
  raw1500 d (prime1498 d p₀ t q).p e g sys pr l u i

omit [IsGalois ℚ E] in
theorem twoPrices1500 (hx : (x₀::t).length < G) :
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
      ∀ l : ℕ,
        price1493 d sys pr a x₀.M x₀.h l =
          (∑ i, tensorBill1500 d p₀ t q sys pr e g u l i) - (Count d:ℝ) * prefix1500 E pr l G ∧
        price1493 d sys pr b (reserveRows187 d) 0 l =
          (∑ i, tensorBill1500 d p₀ (x₀::t) r sys pr f g u l i) -
            (Count d:ℝ) * prefix1500 E pr l G := by
  intro j D g a b
  obtain ⟨e,f,h₀,h₁,ht,ha,hb⟩ := matched1498 d p₀ t x₀ q r hx
  let u := fun z => depth1498 d p₀ t q x₀.h (e.symm z)
  refine ⟨e,f,u,h₀,h₁,fun z => ⟨rfl,ht z⟩,?_⟩
  intro l
  constructor
  · exact decompose1500 d a.p e g x₀.M x₀.h sys pr l ha
  · have h : u = atDepth1499 d b.p f 0 := funext ht
    rw [h]
    exact decompose1500 d b.p f g (reserveRows187 d) 0 sys pr l hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tensorBill1500
#print axioms Erdos366.Skeleton.Neutral.twoPrices1500
