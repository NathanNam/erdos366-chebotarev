import SK1551Lift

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 18000


variable (p₀ : ℕ → ℕ)

omit [IsGalois ℚ E] in
theorem history1551 :
    ∀ᶠ G : ℕ in atTop, ∀ p : ℕ, p.Prime → (G:ℝ)^6 ≤ Real.log p →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      (i : Move1493Wide d G cap) (z : Fin q.p.A × Fin (Count d))
      (r : Fin (G-1)) (m : Move1493Wide d G cap),
      t.reverse[r.val]? = some m →
      (∀ x y, q.p.mix x y = ∏ b, grid1498Wide d t b (q.word x b) (q.word y b)) →
    ∀ (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ),
      (rank1543 d p₀ t q z).1 r ∈ pivots (jetSubspace d m.M 1 g u a) →
    ∃ (D : 𝓞 E) (k : ℕ) (f : Fin k → Fin q.p.A × Fin (Count d)) (w : Fin k → 𝓞 E),
      k ≤ Count d ∧ (∀ (v : PPlace E p) (τ : Gal(E/ℚ)), v.val.abv (τ (D:E)) = 1) ∧
      (∀ l, rank1543 d p₀ t q (f l) < rank1543 d p₀ t q z) ∧
      ∀ x : Fin q.p.A × Alphabet d, ¬active185 d g u a (q.word x.1 r) →
        D * coefficient1551 d p₀ t q i z x = ∑ l, w l * coefficient1551 d p₀ t q i (f l) x := by
  filter_upwards [localPivot1550 d] with G step p hp hb cap W t q i z r m hr hm g u a pivot
  obtain ⟨D,k,f,w,hk,_,hf,_,unit,eq⟩ :=
    step p hp hb m.M m.size g u a ((rank1543 d p₀ t q z).1 r) pivot
  refine ⟨D,k,fun l => replace1551 d p₀ t q z r (f l),w,hk,unit,
    fun l => decreasing1551 d p₀ t q z r _ (hf l),?_⟩
  intro x hx
  obtain ⟨K,h0,h1⟩ := factor1551 d p₀ t q i z r hm m hr x
  rw [h0,← mul_assoc,eq _ hx,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [h1,mul_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.history1551
