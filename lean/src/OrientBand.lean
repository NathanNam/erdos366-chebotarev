import OrientFormula

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (T : Slots K M)

def formulaMix (p : Nat.Primes) (x y : Fin N → Aut K → ℝ) :=
  (∑ i, ∑ j, (localForm T p i j (x i) (y j) + localForm T p i j (y i) (x j))) / 2

theorem total_mix (v : PPlace K p.val) (x y : Fin N → Aut K → ℝ)
    (hx : ∀ i, Sided T (x i)) :
    fullTotal v (x+y) - fullTotal v x - fullTotal v y = formulaMix T p x y := by
  simp only [rect_full,formulaMix,← sub_div,← sum_sub_distrib,Pi.add_apply]
  exact congrArg (· / (2:ℝ)) (sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => rect_expand T v i j _ _ _ _ (hx i) (hx j))

def sampleBand (p : Nat.Primes) (N : ℕ) (u : ℝ) (x : Prof K) (i : Fin N) (g : Aut K) : ℝ :=
  x g ((p.val:ℝ)^i.val*u)

def bandMix (p : Nat.Primes) (N : ℕ) (x y : Prof K) (u : ℝ) :=
  formulaMix T p (sampleBand p N u x) (sampleBand p N u y)

def LabelProfile (x : Prof K) := ∀ u : ℝ, Sided T (fun g => (x g u : ℝ))

theorem band_mix (v : PPlace K p.val) (N : ℕ) (x y : Prof K)
    (hx : LabelProfile T x) (u : ℝ) :
    fullFn N v (x+y) u - fullFn N v x u - fullFn N v y u =
      bandMix T p N x y u := by
  have hh : sampleBand p N u (x+y) = sampleBand p N u x + sampleBand p N u y := by
    funext i g
    simp only [sampleBand,Pi.add_apply,Nat.cast_add]
  exact (congrArg (fun a => fullTotal v a - fullFn N v x u - fullFn N v y u) hh).trans
    (total_mix T v _ _ (fun i => hx ((p.val:ℝ)^i.val*u)))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms total_mix
#print axioms band_mix
