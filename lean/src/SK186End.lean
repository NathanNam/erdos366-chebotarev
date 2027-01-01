import SK186Frame
import SK186RankEnd
import SK186Complete
import SK186Gamma
import SK186Limit
import SK186Scale

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Real Filter Global366.GainLink Global366.RealLocal

/-- Uniform reverse rows. The constants and the complete error sequence
precede the matrix, all auxiliary primes, and all rounding choices. -/
theorem allReverse186 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (X Y : Type) [Fintype X] [Fintype Y] (b : X → ℝ) (D : ℕ → ℝ)
    (hD : ∀ᶠ G : ℕ in atTop, |D G| ≤ (G:ℝ)^2) :
    reverseAt K Y b D := by
  let m := Fintype.card (Letters X Y)
  let e : Fin m ≃ Letters X Y := (Fintype.equivFin _).symm
  let d := power186 m (Fintype.card (K →ₐ[ℚ] ℂ))
  let l := Fintype.card (Letters X Y ⊕ Extra X)
  obtain ⟨C,hC,hframe⟩ := frame186 K
  obtain ⟨u,hu,haux⟩ := ranks186 K X Y
  obtain ⟨k,hfill⟩ := completeBasis186 K X Y
  let err := fun G : ℕ => (Module.finrank ℚ K : ℝ) * drift186 m ((G:ℝ)+1)⁻¹
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err,mul_zero] using (driftLimit186 m).const_mul (Module.finrank ℚ K : ℝ)
  refine ⟨u+5*k,err,by positivity,herr,?_⟩
  filter_upwards [size186 m d l C u,scales186 Y b D hD,haux] with G hsize hscale ha
  intro M hm hM q hq
  let Z := exp ((G:ℝ)^2)
  let H := Z^(d+3)
  let Q := exp ((G:ℝ)^3)
  let s : Letters X Y → ℝ := factors b (D G)
  obtain ⟨hz,hc,hu',hzh,hhq,h₁,h₂,h₃,h₄,h₅,hδ,hsmall,hh⟩ := hsize
  obtain ⟨R,ht,hd,hR,hlo,he⟩ := hframe (Extra X) M s e q Z H Q hz hc hzh hhq h₁ h₂ h₃ h₄ h₅
    hm hM hscale (fun i => (hq.2 i).2.2.2)
  obtain ⟨U,hU,hfull⟩ := ha M hm q hq R ht hd
  have hZQ : Z ≤ Q := hzh.trans hhq
  have hQ : 2 ≤ Q := hz.trans hZQ
  have hQ₅ : Q ≤ Q^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ Q by linarith) (show 1 ≤ (5:ℕ) by decide)
  obtain ⟨T,hT,hB,hfirst⟩ := hfill (Q^5) (hQ.trans hQ₅) G M hm
    (raise186 hM (hZQ.trans hQ₅)) q hq R U ht hd hR
    (raise186 hU (hu'.trans (hZQ.trans hQ₅))) (fun j v => (hfull j v).2)
  refine ⟨R,U,T,ht,hd,raise186 hU (le_add_of_nonneg_right (by positivity)),hT,
    fun i c σ => lastLog186 k G hu (hB i c σ),hfirst,?_,hfull⟩
  have hH : 1 ≤ H := (show (1:ℝ) ≤ 2 by norm_num).trans (hz.trans hzh)
  exact gamma186 M s R U q hH hδ hsmall hh (fun i => (hq.2 i).1.pos)
    (fun i => (hq.2 i).2.2.1) hlo (he U (raise186 hU (hu'.trans hzh)))

/-- Register row 9, exactly the pre-existing specialized statement. -/
theorem reverse186 : reverseRows := by
  intro K _ _ _ _ x y _ n _ _ P S L _ _ _ d _ p₀ hp _
  exact allReverse186 K (Padded d) (Coord n S) (scaledMass d) (reserveDepth d p₀)
    (reserveSmall186 hp _)

example : Erdos366.Skeleton.Depths.reverseRows := reverse186

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.allReverse186
#print axioms Erdos366.Skeleton.Neutral.reverse186
