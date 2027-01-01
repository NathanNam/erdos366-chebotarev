import TwelveJoint

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}

variable {B : Finset Nat.Primes}

def peak (B : Finset Nat.Primes) (x y : F) :=
  (∑ p ∈ B, ∑ v : PPlace F p.val, v.place.weight * localTop x y p v) - Target x y B

def peakMean (B : Finset Nat.Primes) (z : F) (u : Idx → F) :=
  (∑ i, peak B (lhsMark u i) (rhsMark z u i))/24

omit [IsGalois ℚ F] in
theorem peak_bound (hn : Nonrational x y) (ht : admissible B x y T) :
    gain B T ≤ Profile366.mass * height B x y + (Asource + Profile366.contact)/2 +
      peak B x y := by
  rw [peak,Target,add_sub_cancel]
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (Place.weight_pos v.place).le
  obtain ⟨t,_,_,he,hbest⟩ := top_attained hn p v
  rw [← he]
  exact hbest _ (ht p hp v)

omit [IsGalois ℚ F] in
theorem peak_exact (ht : TopOn B x y T) :
    peak B x y = gain B T - Target x y B := by
  unfold peak gain
  congr 1
  apply sum_congr rfl
  intro p hp
  exact sum_congr rfl (fun v _ => by rw [ht.2 p hp v])

theorem peak_stable (hn : Nonrational x y) (ho : Off B x y) (ht : TopOn B x y T) :
    peak B x y ≤ stableGap x y T := by
  rw [peak_exact ht,Target]
  linarith only [top_bound hn ho (show admissible B x y T from fun p _ v => ht.1.1.1.1 p v) ht]

variable {A : ℤ} {S : Finset Nat.Primes}
omit [IsGalois ℚ F] in
theorem peak_average (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-e (U i)))
    (hz : Z^2+Z+1=0) (hn : ∀ i, notReal (e Z) (e (U i)))
    (g : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside Idx (coverPoly A) p (g p)) :
      mass/2 * (∑ p ∈ S, g p * Real.log p.val) - Profile366.contact/2 ≤
        mass/2*((∑ i, Real.log (archSq (e Z) (e (U i)))) / 24) +
          (Spectral93.C+Spectral93.Dplus)/2 + peakMean S Z U := by
  have hh (p : Nat.Primes) (v : PPlace F p.val) :
      ∃ t : Idx → ℝ, p ∈ S →
        (∀ i, Local p (atPlace p v (1-U i)) (atPlace p v (Z-Z^2*U i)) (t i)) ∧
        (Fintype.card Idx:ℝ)*g p ≤ ∑ i, t i := by
    by_cases hp : p ∈ S
    · obtain ⟨t,ht⟩ := local_list e _ U hR Z hz p v (hin p hp)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hp h)⟩
  choose u hu using hh
  let t : Idx → Gains F := fun i p v => u p v i
  have obtainOne (i : Idx) : 
      mass/2 * combined S (t i) - Profile366.contact/2 ≤
        mass * (archMean (lhsMark U i) (rhsMark Z U i) +
          3/4 * peak S (lhsMark U i) (rhsMark Z U i)) +
            (Spectral93.C+Spectral93.Dplus)/2 := by
    have hnr : Nonreal e (1-U i) (Z-Z^2*U i) := by simpa [Nonreal,notReal] using hn i
    have hi : On S (1-U i) (Z-Z^2*U i) (t i) := fun p hp v => (hu p v hp).1 i
    obtain ⟨T,hT,hb⟩ := cover_prices hi
    have hprice := peak_bound (nonrational hnr) hT
    rw [Asource_eq,height] at hprice
    unfold lhsMark rhsMark
    unfold mass at hprice hb ⊢
    linarith only [hprice,hb]
  have hprice := obtainOne
  let L := fun i => archMean (lhsMark U i) (rhsMark Z U i) +
    3/4 * peak S (lhsMark U i) (rhsMark Z U i)
  have h := average_ineq (S:=S) (b:=g) t L (fun p hp v => (hu p v hp).2) hprice
  dsimp only [L,lhsMark,rhsMark] at h
  rw [sum_add_distrib,arch_sum e _ U hR Z hz,← mul_sum,cardIdx,
    show ((24:ℕ):ℝ)=24 by norm_num] at h
  unfold peakMean lhsMark rhsMark
  unfold mass at h ⊢
  linarith only [h]

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms peak
#print axioms peakMean
#print axioms peak_bound
#print axioms peak_exact
#print axioms peak_stable
#print axioms peak_average
