import MarkOrbitSize
import MarkPhase
import PacketCover

/-! A conditional test restricted to the selected octic representatives.
Only the constant frame weight supplied by each packet is needed. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {A : ℤ} {x y Z u : E}

theorem eighth_mass (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u)) :
    ∀ r s : E, r ≠ 0 ∨ s ≠ 0 → slotMass (1-u) (Z-Z^2*u) r s ≤ 1/6 := by
  intro r s hrs
  rw [slotMass_eq hn hrs,lineMarkMass]
  split
  · have hr : (8:ℝ) ≤ (orbitSet (1-u) (Z-Z^2*u)).card :=
      by exact_mod_cast Mark24.orbit_lower hA hz hu
    unfold Profile366.mass
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  · norm_num

/-- Compare only regular presentations within the specified error budget.
Each comparison uses just the constant reciprocal of its operator bound. -/
def OneWeight (x y : E) (δ : ℝ) : Prop :=
  ∀ T : Family E, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → d.DegreeCost δ →
    ∀ Y : System E (Module.finrank ℚ E) n, RepresentsFamily Y x y T →
      d.lengthStatement Y T (fun _ _ => d.Λ⁻¹)

theorem one_of_length (hc : LengthComparison) (hi : Imaginary E) (hn : Nonrational x y)
    (δ : ℝ) : OneWeight x y δ := by
  intro T ht hs n hp he P S L _ _ _ d hd _ Y hy
  exact hc E hi x y hn T ht hs n hp he P S L d hd Y hy _ (weighted_of_operator d.rows d.bound)

theorem one_at_mark {δ : ℝ} (hi : Imaginary E) (hn : Nonrational x y)
    (hc : OneWeight x y δ) (hp : HasDegreePacket x y δ) : AtMark x y δ := by
  intro T ht hs
  obtain ⟨n,hpos,he,P,S,L,_,_,_,d,hr,hb⟩ := hp
  obtain ⟨Y,hy⟩ := family_exists ht n
  have hw := hc T ht ((slotStable_iff hn).mpr hs) n hpos he P S L d hr hb Y hy
  have hf : Frame d.data Y T := by
    unfold Presentation.lengthStatement at hw
    rw [funext (d.lengthPrime_eq Y he),(d.volume_sum Y hn ht hy he).tsum_eq,frameFee_const] at hw
    exact hw
  have hsym := (frame_iff d.data Y x y T he d.mass).mp hf
  have hsp := (transfer_concrete Y hi hn ht hy hpos he _).mp hsym
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have hdeg : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have hfrac := (div_le_iff₀ (mul_pos hdeg hj)).mpr (show errors d.data x y n ≤ _ from hb)
  have htr : factor n / Orders.J n = 6*n/(n+2:ℝ) := (Orders.trace_factor hpos).1
  have hnn : 0 ≤ factor n / Orders.J n := by unfold RealLocal.factor; positivity
  have hval : W 191 unitGrid (common E) / Module.finrank ℚ E ≤ 0.0039725 := by
    rw [common_energy hi,mul_div_cancel_left₀ _ hdeg.ne']
    exact Fixed.source_limit
  unfold degreeBudget at hfrac
  rw [← htr] at hfrac
  linarith only [hsp,hfrac,mul_le_mul_of_nonneg_left hval hnn]

/-- The hypotheses in this test include geometric restrictions proved here. -/
def OnOctet (A : ℤ) (x y : E) : Prop :=
  InCoverField A E ∧ Module.finrank ℚ E ≤ 2592 ∧ Imaginary E ∧ Nonrational x y ∧
  (orbitSet x y).card ∈ Finset.Icc 8 48 ∧
  (∀ r s : E, r ≠ 0 ∨ s ≠ 0 → slotMass x y r s ≤ 1/6) ∧
  (fixedZ E)^2+fixedZ E+1=0 ∧
  ∃ v ∈ octet E A, FullPoly (A:E) v = 0 ∧ x = 1-v ∧ y = fixedZ E-(fixedZ E)^2*v

def OctetLength (A : ℤ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∀ x y : K, OnOctet A x y → ∀ δ : ℝ, 0 ≤ δ → OneWeight x y δ

theorem octet_of_length (hc : LengthComparison) (A : ℤ) : OctetLength A :=
  fun _ _ _ _ _ _ h _ _ => one_of_length hc h.2.2.1 h.2.2.2.1 _

theorem octet_point {e : E →ₐ[ℚ] ℂ} (hA : A ≤ -(2^60))
    (hE : InCoverField A E) (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u=0)
    (hv : u ∈ octet E A) (hf : Z=fixedZ E) (hn : Nonreal e (1-u) (Z-Z^2*u)) :
    OnOctet A (1-u) (Z-Z^2*u) := by
  subst Z
  exact ⟨hE,Mark24.cover_field_2592 hA hE hu hz,cover_imaginary hz,nonrational hn,
    Mark24.orbit_range hA hz hu,eighth_mass hA hz hu (nonrational hn),hz,u,hv,hu,rfl,rfl⟩
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.eighth_mass
#print axioms Global366.SlotEnergy.one_at_mark
#print axioms Global366.SlotEnergy.octet_of_length
#print axioms Global366.SlotEnergy.octet_point
