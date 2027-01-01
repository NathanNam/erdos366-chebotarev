import SK201Choose
import SK201Cover
import SK201Value
import SK201Recover
import SK201Fee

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (sys : WindowPrice.System E)

/-- The common prime now works for the short rows themselves.
All the non-price requirements, the unshifted cold estimate and
the full fee from the grouped comparison hold simultaneously. -/
theorem cold201 (hr : shortRows86) (hi : Imaginary E) (hx : Nonrational x y)
    (hn : 0 < n) (he : Even n) (hd : d.Regular) (h : inputs d b)
    {η : ℝ} (hη : 0 < η) {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ,
      ∃ p : Nat.Primes, max 1 R₀ ≤ Real.log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * Real.log p.val ∧
        ∀ B : ℝ, ∃ (k : Option S × Gal(E/ℚ) → Fin m → ℕ) (R : Sheets201 E S n m),
        (∀ z j, 0 < k z j ∧ B ≤ δ*k z j) ∧
        (∀ z, CoversOrbit184 p (Nat.card (Gal(E/ℚ))) (fun j => logBand hδ (δ*k z j))) ∧
        (∀ u σ i, shortSheet201 d b u σ η (Real.exp δ) (k (u,σ) i) (R u σ i)) ∧
        let H := top201 d t a (m := m)
        let I := band201 d a hδ k
        let W := rowWin201 d a R
        let V := price201 d a k (Real.exp δ) η A
        let F := home201 d b a
        let D := extra201 d b a k (Real.exp δ)
        let T := fixed184 d b U a l + (first d a).markers + ∑ j, Test.win (W j) (I j) (H j)
        let deficit := sys.C.cost (plain d b t U a l) - sys.C.cost T
        (fixed184 d b U a l).Taps ∧ (∀ j, (W j).tau = 0) ∧
        (∀ j (φ : E →+* ℂ) (ω : (first d a).Ω),
          ‖φ (((W j).x ω : E) / ((W j).d : E))‖ ≤ Real.exp (V j)) ∧
        Disjoint F D ∧ T.Covered (F ∪ D) ∧
        deficit ≤ ε / Real.log p.val ∧ deficit ≤ ε ∧ (m:ℝ) * deficit ≤ C * ε ∧
        (∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo) ≤ ε := by
  obtain ⟨A,hA₀,hA⟩ := signalArch201 d a
  obtain ⟨r,hp,hb⟩ := prime184 d b t U a l sys hr hi hx hn he hd h hη hg hf
  refine ⟨A,hA₀,r,hp,fun δ hδ hlt => ?_⟩
  obtain ⟨C,hC,hs⟩ := hb δ hδ hlt
  refine ⟨C,hC,fun ε hε R₀ => ?_⟩
  obtain ⟨p,hu,m,hm,hp⟩ := hs ε hε R₀
  refine ⟨p,hu,m,hm,fun B => ?_⟩
  obtain ⟨B₁,hfee⟩ := fee201 d a hδ m hε
  obtain ⟨k,hk,hcov,hw⟩ := hp (max B B₁)
  obtain ⟨R,hR⟩ := sheets201 d b h η (Real.exp δ) k (fun z i => (hk z i).1.2)
  have hle := hw (plain184 d b U a l + wins201 d t a R hδ k)
    (le_iff_exists_add.mpr ⟨_,rfl⟩) (fun j Z => recover201 d b t U a l R hδ k j Z)
  have hcover := cover201 d b t U a l R hδ k η hR
  rw [fixedMarkers184] at hle hcover
  have hl : 1 ≤ Real.log p.val := (max_le_iff.mp hu).1
  have hx : 0 < Real.log p.val := zero_lt_one.trans_le hl
  refine ⟨k,R,fun z i => ⟨(hk z i).1.1,(max_le_iff.mp (hk z i).2).1⟩,hcov,hR,
    fixedTaps184 d b U a l,fun _ => rfl,value201 d b a R k hR hA,
    disjoint201 d b a k _,hcover,hle,hle.trans (div_le_self hε.le hl),?_,
    hfee k (fun z i => (max_le_iff.mp (hk z i).2).2) R⟩
  apply (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)).trans
  apply (mul_le_mul_of_nonneg_right hm (div_nonneg hε.le hx.le)).trans
  rw [mul_assoc,mul_div_cancel₀ _ hx.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold201
