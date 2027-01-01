import SK186End
import SK185End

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


open Erdos366.BatchGate Erdos366.RingGate Global366.GainLink Global366.RealLocal
open Real
open scoped NumberField BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 17000

variable {X Y : Type} [Fintype X] [Fintype Y] {N : ℕ}

def retained1594 (G : ℕ) (b : X → ℝ) (D₀ bound err : ℝ)
    (M : Matrix (Fin N) (Letters X Y) (𝓞 E)) (q : Fin N → ℕ)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) (Extra X) (𝓞 E))
    (T : Matrix (Fin N ⊕ Extra X) (Letters X Y ⊕ Extra X) (𝓞 E)) : Prop :=
    boundedEntries R (exp ((G:ℝ)^3)^5) ∧
    (∀ i j, i < j → R i j = 0) ∧ (∀ i, R i i = (q i : 𝓞 E)) ∧
    boundedEntries U bound ∧ Function.Bijective T.mulVec ∧
    (∀ i c (σ : E →ₐ[ℚ] ℂ),
      Real.log (max 1 ‖σ (T i c : E)‖) ≤ bound * (G:ℝ)^3) ∧
    let A := appendCols (R * M) U
    let scale : Letters X Y → ℝ := factors b D₀
    (∀ i, T (Sum.inl (Fin.rev i)) = A i) ∧
    (∀ j, |gamma A (Sum.elim scale (fun _ => 1)) (fun i j => j < i) j -
      (gamma M scale (· < ·) j + (Module.finrank ℚ E : ℝ) * Real.log (q j))| ≤ err) ∧
    (∀ j, ∀ v : PPlace E (q j),
      fullAt v.val (appendCols (R * (M.submatrix id (Sum.inr : Tail X Y → Letters X Y))) U) ∧
      fullAt v.val (appendCols R (U.submatrix id (fun _ : Unit => (0 : Extra X)))))

omit [IsGalois ℚ E] in
theorem project1594 {b : X → ℝ} {D₀ bound err : ℝ}
    {M : Matrix (Fin N) (Letters X Y) (𝓞 E)} {q : Fin N → ℕ}
    {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) (Extra X) (𝓞 E)}
    {T : Matrix (Fin N ⊕ Extra X) (Letters X Y ⊕ Extra X) (𝓞 E)}
    (h : retained1594 G b D₀ bound err M q R U T) :
    reverseCertificate G b D₀ bound err M q :=
  ⟨R,U,T,h.2⟩

theorem uniform1594 (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (X Y : Type) [Fintype X] [Fintype Y] (b : X → ℝ) (D : ℕ → ℝ)
    (hD : ∀ᶠ G : ℕ in atTop, |D G| ≤ (G:ℝ)^2) :
    let m := Fintype.card (Letters X Y)
    ∃ (bound : ℝ) (err : ℕ → ℝ), 0 < bound ∧ Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ G : ℕ in atTop,
      ∀ M : Matrix (Fin m) (Letters X Y) (𝓞 K), Function.Bijective M.mulVec →
      boundedEntries M (exp ((G:ℝ)^2)) →
      ∀ q : Fin m → ℕ, admissiblePrimes K G q →
      ∃ R U T, retained1594 G b (D G) bound (err G) M q R U T := by
  intro m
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
  refine ⟨R,U,T,hR,ht,hd,raise186 hU (le_add_of_nonneg_right (by positivity)),hT,
    fun i c σ => lastLog186 k G hu (hB i c σ),hfirst,?_,hfull⟩
  have hH : 1 ≤ H := (show (1:ℝ) ≤ 2 by norm_num).trans (hz.trans hzh)
  exact gamma186 M s R U q hH hδ hsmall hh (fun i => (hq.2 i).1.pos)
    (fun i => (hq.2 i).2.2.1) hlo (he U (raise186 hU (hu'.trans hzh)))

theorem original1594 : reverseRows := by
  intro K _ _ _ _ x y _ n _ _ P S L _ _ _ d _ p₀ hp _
  obtain ⟨B,err,hB,lim,big⟩ := uniform1594 K (Padded d) (Coord n S) (scaledMass d)
    (reserveDepth d p₀) (reserveSmall186 hp _)
  refine ⟨B,err,hB,lim,?_⟩
  filter_upwards [big] with G h M hm hw q hq
  obtain ⟨_,_,_,ht⟩ := h M hm hw q hq
  exact project1594 ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.retained1594
#print axioms Erdos366.Skeleton.Neutral.project1594
#print axioms Erdos366.Skeleton.Neutral.uniform1594
#print axioms Erdos366.Skeleton.Neutral.original1594
