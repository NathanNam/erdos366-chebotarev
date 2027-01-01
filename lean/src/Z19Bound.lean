import Z19Mesh

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

variable {f g : ℝ → ℝ} {β : Type}
    (e : E →+* ℂ_[v.resPrime]) (σ : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (A : β → Fin m → 𝓞 E) (a : ℝ) (U : List β)
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ n))

/-- One band and error tolerance for all original profiles. The two
directions see only the row count or the input rank respectively. -/
theorem mesh_bound (M : Matrix (Fin m) (Fin m) (𝓞 E)) (P : ℕ)
    {F G : β → ℝ → ℝ} {V W : Fin m → ℝ → ℝ} (hκ : 0 < κ)
    (hG : ∀ j, Fits Z n (zoomed v.resPrime κ k (G j)))
    (hF : ∀ j, Fits Z n (zoomed v.resPrime κ k (F j)))
    (hW : ∀ j, Fits Z n (zoomed v.resPrime κ d (W j)))
    (hV : ∀ j, Fits Z n (zoomed v.resPrime κ d (V j)))
    {ε : ℝ} (hs : IsBand s) (hε : 0 < ε)
    (wg : ∀ j, Window 0 (G j)) (wf : ∀ j, Window 0 (F j))
    (ww : ∀ j, Window 0 (W j)) (wv : ∀ j, Window 0 (V j))
    (hr : ∀ j u, 0 < u → F j u ≤ G j u ∧ G j u ≤ F j u + Columns.level s ε u)
    (ht : ∀ j u, 0 < u → V j u ≤ W j u ∧ W j u ≤ V j u + Columns.level s ε u) :
    let gain := fun W G => increment (up a) (flagRead Z I n d M (up a) W)
      ((rowRead Z I n k e σ q A a G U).pull (up a) (times Y P))
    let C := (Fintype.card (Over.Ix E):ℝ) * n * (ε * width s)
    gain W G - gain V F ≤ BProbe.scale Z.U I (U.length * C) ∧
    gain V F - gain W G ≤ BProbe.scale Z.U I (m * C) := by
  intro gain C
  constructor
  · refine (gain_error I e σ q A a U M P hκ hG hF hW hV).trans
      ((BProbe.scale_le Z.U I).mpr ?_)
    have hzero : (∑ j, charge E n (V j) (W j)) = 0 :=
      Finset.sum_eq_zero fun j _ => charge_zero E n (fun u hu => (ht j u hu).1)
    rw [hzero,add_zero]
    exact sum_charge U E n hs hε wg wf (fun j u hu => (hr j u hu).2)
  · refine (gain_error I e σ q A a U M P hκ hF hG hV hW).trans
      ((BProbe.scale_le Z.U I).mpr ?_)
    have hzero : (fun j => charge E n (F j) (G j)) = fun _ => (0:ℝ) :=
      funext fun j => charge_zero E n (fun u hu => (hr j u hu).1)
    rw [hzero,List.map_const',List.sum_replicate,nsmul_zero,zero_add]
    have hsum : (∑ j, charge E n (W j) (V j)) ≤ ∑ _ : Fin m, C :=
      Finset.sum_le_sum fun j _ => charge_le E n hs hε (ww j) (wv j)
        (fun u hu => (ht j u hu).2)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hsum

end
end Erdos366.Aligned
