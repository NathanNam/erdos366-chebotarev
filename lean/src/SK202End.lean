import SK202Cold
import SK202Top
import SK202Warm
import SK202Late
import SK202Extra
import SK202Lip
import SK201End
import SK177Limit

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
open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (sys : WindowPrice.System E)

/-- The original consumer, using a single test with the exact signed
endpoint shift. The only additional local reading premise is at a
resonant row over an extra prime. -/
theorem tiles202 (hr : shortRows86) (hi : Imaginary E) (hx : Nonrational x y)
    (hn : 0 < n) (he : Even n) (hd : d.Regular) (h : inputs d b)
    {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i)
    (hj : resonant202 d b t U a l) :
    tiles177 d b t U a l sys := by
  intro ε hε
  obtain ⟨η,hη,hlo⟩ := lower202 d b t U a l sys hε
  obtain ⟨A,_,r,hr₀,hs⟩ := cold201 d b t U a l sys hr hi hx hn he hd h hη hg hf
  obtain ⟨r₁,hr₁,h₁⟩ := width202 d hη
  obtain ⟨r₂,hr₂,h₂⟩ := hj η hη
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hr₀ (lt_min hr₁ hr₂))
  obtain ⟨h₀,hr₁',hr₂'⟩ := (show δ < r ∧ δ < r₁ ∧ δ < r₂ from
    ⟨(lt_min_iff.mp hδ').1,lt_min_iff.mp (lt_min_iff.mp hδ').2⟩)
  have hrp := Real.one_lt_exp_iff.mpr hδ
  obtain ⟨B,hB⟩ := bound202 d t a hδ hη A (h₁ δ ⟨hδ,hr₁'⟩)
  obtain ⟨K,hK,hj⟩ := h₂ δ hδ hr₂'
  obtain ⟨C,hC,hp⟩ := hs δ hδ h₀
  obtain ⟨D,hD,N₁,hN₁⟩ := log202 d.mesh hrp
  obtain ⟨N₂,hN₂⟩ := cooling202 d.mesh hrp hK
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (bandAvoid183 d.mesh (b.pr ∪ large d a) hrp)
  let X := (Fintype.card (Option S × Gal(E/ℚ)) : ℝ) * (K*D)
  obtain ⟨e,he₀,he₁,he₂⟩ := chooseCost202 hε (show 0 ≤ X by unfold X; positivity) hC.le
  obtain ⟨_,_,m,_,hband⟩ := hp e he₀ 0
  obtain ⟨N₄,hN₄⟩ := hj m
  let N := max (max N₁ N₂) (max N₃ N₄)
  obtain ⟨k,R,hk,_,hR,htaps,htau,hval,hdis,hcover,_,hdef,hprod,hfee⟩ :=
    hband (max B (δ*N))
  have hk' := late202 k N (fun z i => (hk z i).2) hδ
  have hN (z i) : N₁ ≤ k z i ∧ N₂ ≤ k z i ∧ N₃ ≤ k z i ∧ N₄ ≤ k z i := by
    have hle := (hk' z i).2
    unfold N at hle
    simp only [max_le_iff] at hle
    exact ⟨hle.1.1,hle.1.2,hle.2⟩
  refine ⟨fixed184 d b U a l,index201 d a (m := m),inferInstance,rowWin201 d a R,
    band201 d a hδ k,top201 d t a,price201 d a k (Real.exp δ) η A,
    extra201 d b a k (Real.exp δ),htaps,htau,hval,hdis,hcover,hdef.trans he₁,?_,
    hfee.trans he₁,?_,?_⟩
  · have ht := tapCost202 d b (fun u => t u - delta d u + 3*η) U a l R hδ k sys
      (shift202 d t a hδ k η A) (hB m k (fun z i => (hk' z i).1))
    rw [fixedMarkers184] at ht
    exact ht.trans hlo
  · intro p hp v
    have hw := warm202 d b t U a l R hδ k sys p v η hR
      (fun z i => hN₃ _ (hN z i).2.2.1 p hp)
    rw [fixedMarkers184] at hw
    exact hw
  have hsum := extras202 d b t U a l R hδ k sys hK hD.le (mul_nonneg hC.le he₀.le)
    h hR (fun z i => hN₁ _ (hN z i).1) (fun z i => hN₂ _ (hN z i).2.1)
    (hN₄ k R (fun z i => (hN z i).2.2.2) hR)
  rw [fixedMarkers184] at hsum
  exact (hsum hprod).trans he₂

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tiles202
