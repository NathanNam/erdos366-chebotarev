import CA77Tree
import BV78Read
namespace Erdos366.CoordinateGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}

variable {β : Type}

/-- Transfer all coefficients at once. Only the reduced computation and
the literal root type are used. No sector type for the raw product is assumed. -/
theorem transmit {I : Sector} {j : ℕ} {a b H h : ℝ} (hκ : 0 < κ)
    (ha : 0 < a) (hh : 0 ≤ h) (hh' : H ≤ h) {hd : 0 < d} {δ : ModO E (p^L)}
    {Ω : World Z.series} {z y : Ω.Val (fun _ => Extension d δ)}
    (typed : Ω.Typed I y) (close : Ω.At (up h) (y-z))
    (jets : JetsAt Z ι σ hd δ Ω I j m (rise 0 H (Icc a b)) z) :
    JetsAt Z ι σ hd δ Ω I j m (rise 0 H (Icc a b)) y := by
  have high := upper Z I ι σ 0 j L m hκ ((isBand_Icc ha b).window_rise 0 H) hh
    (Eventually.of_forall fun u => by
      by_cases e : u ∈ Icc a b
      · rw [rise_of_mem _ _ e]; exact max_le hh hh'
      · rw [rise_of_notMem _ _ e]; exact hh)
  rw [zero_add] at high
  intro k
  have ht : Ω.Typed I (readAt Ω hd δ k y) := typed.map (fun _ => coeff hd δ k)
  have hdif : Ω.At (up h) (readAt Ω hd δ k y - readAt Ω hd δ k z) := by
    have c := close.map (fun _ => coeff hd δ k)
    have e : readAt Ω hd δ k y - readAt Ω hd δ k z =
        (fun i w => coeff hd δ k ((y-z) i w)) := by
      funext i w
      exact (map_sub (coeff hd δ k) (y i w) (z i w)).symm
    rw [e]
    exact c
  have ht' := World.has_tap.mpr ⟨ht.sub (jets k).typed,hdif⟩
  simpa only [sub_add_cancel] using (ht'.mono high).add (jets k)

/-- The full upward implication for an ordered tree and the actual literal
shadow in Through. Only the leaf readings are supplied. The comparison
itself chooses the term in the reduced extension algebra. -/
theorem literal_coordinates {I : Sector} {t : Tree β Unit} {w f : β → ℕ}
    {G : ℕ} {lo hi : β → ℝ} {a b U h : ℝ}
    {hd : 0 < d} {δ : 𝓞 E} {Ω : World Z.series}
    {x : β → Ω.Val (fun _ => Extension d δ)} {z : Ω.Val (fun _ => Extension d δ)}
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hL : J+n-1 ≤ L) (hm : L < m)
    (ha : 0 < a) (hab : a ≤ b) (hU : 0 ≤ U)
    (budget : (b/κ)*U ≤ top v.resPrime n L m) (height : U/3^depth t ≤ h)
    (ord : Ordered I t) (count : total w t ≤ J) (down : Downward G t f)
    (cover : ∀ i, 0 < w i → 0 < lo i ∧ Icc a b ⊆ Icc (lo i) (hi i))
    (input : Leaves (fun B i =>
      Input Z ι σ hd (modO (p^L) δ) Ω B (w i) n m U
        (markerBand κ (1/(2:ℝ)^f i) (lo i) (hi i) (Real.exp (-((Real.log G)^2))))
        (fun r a₀ => extend d δ (modO (p^L)) (x i r a₀))) t)
    (typed : Ω.Typed (rootSector t) z)
    (through : Erdos366.ImageGate.Through Ω I t x z h) :
    ∀ k, Ω.Has (arithmetic Z (rootSector t) ι σ 0 (total w t) L m
      (rise 0 (U/3^depth t) (Icc (a/κ) (b/κ))))
      (fun r a₀ => modO (p^L) (coeff hd δ k (z r a₀))) := by
  let S := fun i => markerBand κ (1/(2:ℝ)^f i) (lo i) (hi i) (Real.exp (-((Real.log G)^2)))
  have inc : Included w S t (a/κ) (b/κ) := by
    intro i pos q hq y hy
    obtain ⟨hl,hs⟩ := cover i pos
    apply (down.2.2 i).2.2 κ hκ (lo i) (hi i) hl (Icc a b) hs
    refine ⟨y*κ,⟨(div_le_iff₀ hκ).mp hy.1,(le_div_iff₀ hκ).mp hy.2⟩,q,hq,?_⟩
    rw [mul_div_cancel_right₀ _ hκ.ne']
  let red := extend d δ (modO (p^L))
  have := finite_ring hd (modO (p^L) δ)
  have comp := through (fun _ => red)
  obtain ⟨y,run⟩ := comp.1
  have hz : 0 ≤ U / 3 ^ depth t := by positivity
  have riseup := tree_jets hκ hJ hn hL hm (div_pos ha hκ) (div_le_div_of_nonneg_right hab hκ.le)
    hz (le_of_eq (div_mul_cancel₀ _ (by positivity))) budget ord count inc input run
  have conclusion := transmit hκ (div_pos ha hκ) (hz.trans height) height
    (typed.map (fun _ => red)) (comp.2.1 y run) riseup
  intro k
  have eq : (fun r a₀ => modO (p^L) (coeff hd δ k (z r a₀))) =
      readAt Ω hd (modO (p^L) δ) k (fun i w => red (z i w)) := by
    funext i w
    exact (specialize hd δ (modO (p^L)) k (z i w)).symm
  rw [eq]
  exact conclusion k

end
end Erdos366.CoordinateGate
