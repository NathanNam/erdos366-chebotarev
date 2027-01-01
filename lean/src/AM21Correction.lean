import AM21Det
import AL21End

namespace Erdos366.Leading
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Erdos366.Flag Erdos366.SourceLists Erdos366.Bands
open Erdos366.GraphLift Erdos366.Layer Erdos366.Cells Erdos366.ManyBlocks
open OAI.NumberTheory.Beal.Jets NumberField Set MeasureTheory
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m n : ℕ}
    (A : Family p β) (G : β → Fontaine.Branch p E) (q : β → ℕ)
    (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E) (Y : Data p E m)
    (v : Fontaine.Branch p E) (x : ℝ) [Fintype β]
    (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)
    (i : Cell A false γ) (t : Layer.Slot p E)
local notation "τ₁" => location G q i
local notation "q₁" => countAt q i
local notation "b₁" => outer q pos D i

def strand (x : ℝ) : ℝ :=
  (sourceBand p (piece color i) t.1).indicator
    (fun a => -Real.log ‖t.2 (factorAt τ₁ q₁ b₁ (C i) t)‖ / a^2) x

def weight : ℝ :=
  if Nonempty (Original A G q x v) then
    -Real.log ‖v (sourceDet A G q pos D Y v x)‖ / x^2 else 0

variable [Fintype γ]
theorem at_branch (hv : Valid G q pos D C) (hr : Represents G q Y color C r) :
    (∑ a : Cell A false γ, ∑ z ∈ (occupied (location G q a)).filter (fun z => z.2 = v),
      strand A G q pos D color C a z x) = weight A G q pos D Y v x := by
  unfold weight
  by_cases hx : Nonempty (Original A G q x v)
  · obtain ⟨⟨b,s⟩,⟨hb,hs⟩,hu⟩ := (once_per_slot (A := A) G q color v x).mp hx
    have ma : (s,v) ∈ (occupied (location G q b)).filter (fun z => z.2 = v) :=
      Finset.mem_filter.mpr ⟨hb,rfl⟩
    rw [ite_eq_left hx,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem _ ma]
      · unfold strand
        rw [indicator_of_mem hs]
        exact congrArg (fun z : ℝ => -Real.log z / x^2)
          (at_source A G q pos D Y v x color C r b s hv hr hs)
      · rintro ⟨l,w⟩ ht hn
        obtain ⟨ht,hw⟩ := Finset.mem_filter.mp ht
        change w = v at hw
        subst w
        refine indicator_of_notMem (fun hz => hn ?_) _
        exact Prod.ext (congrArg Prod.snd (hu (b,l) ⟨ht,hz⟩)) rfl
    · intro a _ hn
      refine Finset.sum_eq_zero ?_
      rintro ⟨l,w⟩ ht
      obtain ⟨ht,hw⟩ := Finset.mem_filter.mp ht
      change w = v at hw
      subst w
      exact indicator_of_notMem (fun hz => hn (congrArg Prod.fst (hu (a,l) ⟨ht,hz⟩))) _
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero ?_
    rintro ⟨l,w⟩ ht
    obtain ⟨ht,hw⟩ := Finset.mem_filter.mp ht
    change w = v at hw
    subst w
    exact indicator_of_notMem (fun hz => hx
      (supported G q color v x (A := A) (y := (a,l)) ⟨ht,hz⟩)) _

def original : ℝ := ∑ v ∈ Finset.univ.image G, weight A G q pos D Y v x

theorem at_every_frequency (hv : Valid G q pos D C) (hr : Represents G q Y color C r) :
    original A G q pos D Y x =
      ∑ a : Cell A false γ, ∑ z ∈ occupied (location G q a), strand A G q pos D color C a z x := by
  unfold original
  simp only [← at_branch A G q pos D Y _ x color C r hv hr,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  have hj : (location G q a j).2 ∈ Finset.univ.image G :=
    Finset.mem_image_of_mem G (Finset.mem_univ j.val.val.2)
  simp [hj]

theorem integrated (hc : ∀ y, MeasurableSet {u | color u = y})
    (hv : Valid G q pos D C) (hr : Represents G q Y color C r) :
    IntegrableOn (fun x => original A G q pos D Y x) (Ioi 0) ∧
    (∫ x in Ioi 0, original A G q pos D Y x) = determinantCost G q pos D C color := by
  have hb (a : Cell A false γ) (z : Layer.Slot p E) :
      OAI.NumberTheory.Beal.Profile.IsBand (sourceBand p (piece color a) z.1) :=
    band_image (band_piece hc a)
      (zpow_pos (show (0:ℝ) < p.val by exact_mod_cast p.property.pos) z.1)
  have hp (a : Cell A false γ) (z : Layer.Slot p E) :
      sourceBand p (piece color a) z.1 ⊆ Ioi 0 := fun _ hz => (hb a z).pos hz
  have h₁ (a : Cell A false γ) (z : Layer.Slot p E) (_ : z ∈ occupied (location G q a)) :
      Integrable (strand A G q pos D color C a z) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_indicator_iff (hb a z).measurable).mpr ?_
    rw [inter_eq_self_of_subset_left (hp a z)]
    exact band_integrable (hb a z) _ continuous_const
  have h₂ (a : Cell A false γ) (_ : a ∈ Finset.univ) :
      Integrable (fun x => ∑ z ∈ occupied (location G q a), strand A G q pos D color C a z x)
      (volume.restrict (Ioi 0)) := integrable_finsetSum _ (h₁ a)
  have h₃ : (fun x => original A G q pos D Y x) = fun x =>
      ∑ a : Cell A false γ, ∑ z ∈ occupied (location G q a), strand A G q pos D color C a z x :=
    funext fun x => at_every_frequency A G q pos D Y x color C r hv hr
  change IntegrableOn (fun x => original A G q pos D Y x) (Ioi 0) ∧
    (∫ x in Ioi 0, (fun z => original A G q pos D Y z) x) = _
  rw [h₃]
  refine ⟨integrable_finsetSum _ h₂,?_⟩
  rw [integral_finsetSum _ h₂,determinantCost]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (h₁ a),sourceCost]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold strand
  rw [setIntegral_indicator (hb a z).measurable, inter_eq_self_of_subset_right (hp a z)]

end
end Erdos366.Leading


namespace Erdos366.Leading
open Erdos366.SourceLists

open Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (t : ℝ)

variable (pos : β → Fin m)

open Erdos366.Depth
open Erdos366.Primary Erdos366.BlockFlag
open Erdos366.Fibres
open scoped TensorProduct
open Erdos366.HeadBlock Erdos366.GraphLift
variable [Fintype β] {k l : ℕ} {γ : Type} [Fintype γ]
  (D : Fin m → Fin l → 𝓞 E) (B₀ : Plan k l) (a : ℕ → ℝ) (sep : Separate A g pos)
  (V : Table A q γ E l) (r : Allocation A q γ)
local notation "π₀" => layout m l
local notation "d₀" => (shifted B₀ a)
local notation "g₀" => (tag (v := v) e g)

variable (F : Data v.resPrime E l) (color : ℝ → γ)

def OriginalCost [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat l (ModO E Q)) {S : Type} [CommRing S]
    (φ : S →+* (prism v.resPrime).R E) (X : Bases S B₀) : Prop :=
  let J := Prefix.joined Z I e L d b H U (left π₀ ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord (Fin (m+l)) (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord (Fin (m+l))
    (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let W := Prefix.forms Z.series I (up b) (dvd_refl (P*n))
      (difference (left π₀) (fun i => BlockFlag.pad π₀ (D i))) (fun _ => up (b+t)) Finset.univ.toList ⊔
    tapsAt π₀ he Z.series I (up b) (fun j => up (b + d₀ j)) N Finset.univ.toList
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord (Fin (m+l)) (Prefix.red E (mul_dvd_mul_left P hs)))
  (Prefix.triple B M W T).cap (up b) - B.cap (up b) =
    BProbe.scale Z.U I ((∑ j ∈ Finset.range k,
      (a j * sourceMass g₀ F j + blockVolume q B₀ φ X g₀ r V color j)) -
      (∫ x in Ioi 0, Erdos366.Leading.original A g₀ q pos D F x) - contact_total A e g q pos sep)

theorem rewritten [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat l (ModO E Q)) {S : Type} [CommRing S]
    (φ : S →+* (prism v.resPrime).R E)
    (X : Bases S B₀)
    (hc : ∀ y, MeasurableSet {u | color u = y})
    (hv : Realizes B₀ g₀ q pos D F color V r)
    : ListCost Z I A e g q L d P b U H t pos D B₀ a sep V r F color s hd hs he N φ X ↔
      OriginalCost Z I A e g q L d P b U H t pos D B₀ a sep V r F color s hd hs he N φ X := by
  unfold ListCost OriginalCost
  rw [(integrated A g₀ q pos D F color V r hc hv.1 hv.2.2).2]

end
end Erdos366.Leading
