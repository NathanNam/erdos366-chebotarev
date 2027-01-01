import SK1595End
import SK1529End
import SK1497Assets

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
set_option maxHeartbeats 550000
set_option maxRecDepth 13000

variable (T : Type) [Fintype T] (sys : WindowPrice.System E)
    (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (cap : ℝ)
    (W : ℕ → ℝ) (q : ∀ G, Plan d G)


omit [IsGalois ℚ E] in
theorem retainedShape1602 (p : ∀ G, Plan (blank1593 d T) G)
    (hq : ∀ᶠ G in atTop, q G = retain1595 d T (p G))
    (hp : packetShape1497 (blank1593 d T) p) :
    packetShape1497 d q := by
  obtain ⟨⟨C,k,hC,hf⟩,hm⟩ := hp
  refine ⟨⟨C,k,hC,?_⟩,?_⟩
  · filter_upwards [hq,hf] with G eq ht
    rw [eq]
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · exact fun a c => ht.2.2.1 a (letters1595 d T c)
    · exact fun a c => ht.2.2.2 a (letters1595 d T c)
  · intro k
    filter_upwards [hq,hm k] with G eq h
    rw [eq]
    intro l
    refine ⟨(h l).1,?_⟩
    intro a i
    have mean := (h l).2 a (padded1595 d T i)
    rcases i with j|z <;> exact mean

omit [IsGalois ℚ E] in
theorem shape1602 (hp : 0 < cap) (hs : splitSequence E pr p₀)
    (hw : Tendsto (fun G => W G / (G:ℝ)^100) atTop (𝓝 1))
    (ha : ∀ᶠ G in atTop, ∃ (t : List (Move1493Wide (blank1593 d T) G cap))
      (u : Array1497Wide (blank1593 d T) p₀ t (W G)), q G = retain1595 d T u.p)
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
    exact (rangeFloor1497Wide (blank1593 d T) p₀ t u hp a).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · intro ε he
    filter_upwards [ha,widthScale1497 (blank1593 d T) p₀ pr hs W hw ε he] with G hi h
    obtain ⟨t,u,hu⟩ := hi
    rw [hu]
    exact fun a => h _ (rangeWidth1497Wide (blank1593 d T) p₀ t u a)

theorem assets1602 (hp : 0 < cap) (hs : splitSequence E pr p₀)
    (hw : Tendsto (fun G => W G / (G:ℝ)^100) atTop (𝓝 1))
    (ha : ∀ᶠ G in atTop, ∃ (t : List (Move1493Wide (blank1593 d T) G cap))
      (u : Array1497Wide (blank1593 d T) p₀ t (W G)), q G = retain1595 d T u.p)
    (hq : pieces1497 d sys pr q) :
    common d sys pr q := by
  obtain ⟨hpq,hz,hb,hj⟩ := hq
  have hg := shape1602 d T p₀ pr cap W q hp hs hw ha hpq
  exact ⟨hg,reserve231 d sys pr q hg hz hb,hj⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.retainedShape1602
#print axioms Erdos366.Skeleton.Neutral.shape1602
#print axioms Erdos366.Skeleton.Neutral.assets1602
