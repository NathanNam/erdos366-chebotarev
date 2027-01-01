import SK1497Scale
import SK1497Arrays
import SK231End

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

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (W : ℕ → ℝ) (q : ∀ G, Plan d G)

def packetShape1497 (q : ∀ G : ℕ, Plan d G) : Prop :=
  (∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ᶠ G : ℕ in atTop,
    currentBands d (q G) ∧ oldBands d (q G) C k ∧ separates d (q G) ∧
    heights d (q G) C) ∧
  ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∀ l : L,
    |((q G).tag l).mass / (q G).out.mass - 1| ≤ tiny k G ∧
    ∀ a i, squareMean d (q G) a i l ≤
      Real.exp (2 * (omega d (q G) a i l + GainLink.fieldDisc E / 2 -
        Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny k G))

omit [IsGalois ℚ E] in
theorem shape1497 (hp : 0 < cap) (hs : splitSequence E pr p₀)
    (hw : Tendsto (fun G => W G / (G:ℝ)^100) atTop (𝓝 1))
    (ha : ∀ᶠ G in atTop, ∃ (t : List (Move1493 d G cap))
      (u : Array1497 d p₀ t (W G)), q G = u.p)
    (hq : packetShape1497 d q) :
    geometry d q := by
  obtain ⟨⟨C,k,hC,hf⟩,hm⟩ := hq
  refine ⟨⟨max C cap,k,hC.trans_le (le_max_left _ _),?_⟩,?_,hm⟩
  · filter_upwards [ha,hf] with G hi ht
    refine ⟨ht.1,?_,ht.2.2.1,?_,?_⟩
    · have h := ht.2.1
      refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),?_⟩
      intro a z hz
      obtain ⟨h₀,h₁,h₂⟩ := h.2 a z hz
      exact ⟨h₀,(one_div_le_one_div_of_le hC (le_max_left _ _)).trans h₁,
        h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg (Real.log_natCast_nonneg _) _))⟩
    · intro a c z k σ
      have hz := ht.2.2.2 a c z k σ
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_max_left C cap) (by positivity : 0 ≤ (G:ℝ)^100))
      exact ⟨hz.1.trans hh,fun l => (hz.2 l).trans hh⟩
    obtain ⟨t,u,hu⟩ := hi
    rw [hu]
    intro a
    exact (rangeFloor1497 d p₀ t u hp a).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · intro ε he
    filter_upwards [ha,widthScale1497 d p₀ pr hs W hw ε he] with G hi h
    obtain ⟨t,u,hu⟩ := hi
    rw [hu]
    exact fun a => h _ (rangeWidth1497 d p₀ t u a)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.packetShape1497
#print axioms Erdos366.Skeleton.Neutral.shape1497
