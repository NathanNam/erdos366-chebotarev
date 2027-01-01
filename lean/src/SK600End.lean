import SK599End
import SK588End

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


open WindowPrice Finset
open scoped BigOperators
attribute [local instance] Cone.costs
set_option maxHeartbeats 7400000
set_option maxRecDepth 23000

theorem width600 {κ q m : ℝ} {B : Band} (h : 0 < κ)
    (hz : (κ/B.hi,κ/B.lo) = (q,q+m)) : 0 < m := by
  have hlt : κ / B.hi < κ / B.lo := div_lt_div_of_pos_left h B.pos B.lt
  have h₀ : κ/B.hi = q := congrArg Prod.fst hz
  have h₁ : κ/B.lo = q+m := congrArg Prod.snd hz
  linarith

omit [IsGalois ℚ E] in
theorem live600 (p : Plan d G) (h : ∃ i, (p.current i).Nonempty) :
    Nonempty (batch597 d p) := by
  obtain ⟨i,z,hz⟩ := h
  have hl : z.1 ∈ active596 d p i := mem_image_of_mem Prod.fst hz
  have hb : 0 < batch G := Nat.cast_pos.mp (batch_pos G)
  exact ⟨((⟨0,p.many⟩,⟨i,⟨z.1,hl⟩⟩),⟨0,hb⟩)⟩

theorem marker600 (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    ∃ sys : WindowPrice.System E, paired sys ∧ validPaired sys ∧
    ∀ {x y : E} {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
      (d : Presentation x y P S L n) (p : Plan d G)
      (s : Gal(E/ℚ) → Prop) (F : ↥d.positiveMass → L → Fin 2 → Band)
      (B : Fin 2 → Band) (q t m w Y : ℝ),
      (∃ i, (p.current i).Nonempty) →
      (∀ a, p.old a = ∅) →
      (∀ (φ : E →+* ℂ) g, s (partner φ g) ↔ ¬ s g) →
      (∀ i (l : ↥(active596 d p i)), fiber596 d p i l.val =
        univ.image (label592 l.val s (F i l.val))) →
      (∀ i (l : ↥(active596 d p i)) j, expanded d l.val (F i l.val j) p.κ₀ p.pos G = B j) →
      Sensor.ratio (B 1) = Sensor.ratio (B 0) →
      (p.κ₀/(B 0).hi,p.κ₀/(B 0).lo) = (q,q+m) →
      (p.κ₀/(B 1).hi,p.κ₀/(B 1).lo) = (t,t+w) →
      1 ≤ Y →
      (∑ j, mass598 d p j * mean598 d p j) ≤ (∑ j, mass598 d p j) * Y^2 →
      (∀ j : rows597 d p, Y^2 + jointConstant * Y ≤
        (Real.sqrt (1 + rmsCap d p j.1 j.2.1 j.2.2.val ^ 2))^2 + jointConstant *
          ((Fintype.card Gal(E/ℚ) : ℝ) - 1) * Real.sqrt (1 + rmsCap d p j.1 j.2.1 j.2.2.val ^ 2)) →
      ∀ (U : Test E (Calibration.first d p).env), U.Taps →
        ∀ V : Finset (FinPlace E),
        let T := U + (Calibration.first d p).markers
        ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v p.κ₀).cost T) ≤
          normalizer (Calibration.first d p) * archFee d p := by
  obtain ⟨sys,hp,hv,h⟩ := orbit588 E
  refine ⟨sys,hp,hv,?_⟩
  intro x y P S L _ _ _ n G d p s F B q t m w Y hn ho hs hu he hr h₀ h₁ hy hcap hlog U hU V
  have : Nonempty (batch597 d p) := live600 d p hn
  have hm : 0 < m := width600 (B:=B 0) p.pos h₀
  have hw : 0 < w := width600 (B:=B 1) p.pos h₁
  have hwins := h (X:=Assign d p (onX d)) (A:=(Calibration.first d p).env) s U (window597 d p) B (fun _ => (G:ℝ)^300) V p.κ₀
    (fun j => mass598 d p j.1) (sample598 d p) q t m w Y hs hU p.pos
    (fun j => (p.tag j.1.2.2.val).mass_pos)
    (fun _ _ _ => le_rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) hr h₀ h₁ hy (pool598 d p Y hcap)
  dsimp only
  rw [markers597 d p s F B hu he ho]
  exact hwins.trans (fee599 d p s F B hu he hs hm hw h₀ h₁ Y hy hlog ho)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.width600
#print axioms Erdos366.Skeleton.Neutral.live600
#print axioms Erdos366.Skeleton.Neutral.marker600
