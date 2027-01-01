import SK1758End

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


open Erdos366.QuotientTerm
open Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

theorem limit1759 (k e v cap : ℝ) (hk : 0 ≤ k) :
    ∀ᶠ G : ℕ in atTop, k * (2*(cap*G)*(e*((v+11)*(G:ℝ)^5)) + 12) ≤ (G:ℝ)^39 := by
  let D := k * (2*cap*(e*(v+11)) + 12)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop D),
    eventually_ge_atTop 1] with G hD hG
  have h : (1:ℝ) ≤ G := by exact_mod_cast hG
  calc
    _ ≤ D * (G:ℝ)^6 := by
      unfold D
      rw [mul_assoc k]
      apply mul_le_mul_of_nonneg_left _ hk
      linarith only [one_le_pow₀ h (n:=6)]
    _ ≤ (G:ℝ) * (G:ℝ)^6 := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = (G:ℝ)^7 := (pow_succ' _ 6).symm
    _ ≤ _ := pow_le_pow_right₀ h (by decide)

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem all1759 (hp : splitSequence E pr p₀) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (hc : 0 < cap) (K : ℝ) {I : Type} [Fintype I] [Nonempty I] :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ i : I → Alphabet d, ∃ w : Fin p.A → ℝ,
        ∀ l : ℕ, l ≤ 2*G^40 → |discrepancy230 d p i pr sys.C w l| ≤ (G:ℝ)^39 := by
  filter_upwards [point1758 d sys p₀ pr cap Z C shape current hp rep hC hc K (I:=I),
    limit1759 (Fintype.card I) (Module.finrank ℚ E) (Fintype.card (Alphabet d)) cap
      (Nat.cast_nonneg _)] with G h lim r hs t ht j p i
  exact ⟨center1757 d p i pr (reserveDepth d p₀ G),fun l hl =>
    (h r hs t ht j i l hl).trans lim⟩

theorem endpoints1759 (hp : splitSequence E pr p₀) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (hc : 0 < cap) (K : ℝ) {I : Type} [Fintype I] [Nonempty I] (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ i : I → Alphabet d, ∃ w : Fin p.A → ℝ,
        let f := discrepancy230 d p i pr sys.C w
        ∀ u : ℕ, 1 ≤ u → u ≤ k → |f u| ≤ (G:ℝ)^39 ∧ |f (G^40+u)| ≤ (G:ℝ)^39 := by
  filter_upwards [all1759 d sys p₀ pr cap Z C shape current hp rep hC hc K (I:=I),
    eventually_ge_atTop k] with G h hg r hs t ht j p i
  obtain ⟨w,hw⟩ := h r hs t ht j i
  refine ⟨w,?_⟩
  intro f u _ hu
  have small : u ≤ G^40 := (hu.trans hg).trans (Nat.le_self_pow (by decide) _)
  exact ⟨hw u (by omega),hw _ (by omega)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.limit1759
#print axioms Erdos366.Skeleton.Neutral.all1759
#print axioms Erdos366.Skeleton.Neutral.endpoints1759
