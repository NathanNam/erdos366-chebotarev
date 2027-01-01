import SK1810End
import CZ12Full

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.RunFactors
open Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
omit [IsGalois ℚ E]

omit [Fact p.Prime] [Fintype ι] in
theorem distinct1815 (w : ι ≃ PPlace E p) (g : Gal(E/ℚ)) :
    Function.Injective (fun i => primeAt (w i) g) := by
  intro i j eq
  have h : (w i).val.comap g.toRingHom = (w j).val.comap g.toRingHom :=
    IsDedekindDomain.HeightOneSpectrum.ext eq
  apply w.injective
  have h' : (w i).comap g.toRingHom = (w j).comap g.toRingHom := Subtype.ext h
  exact (PPlace.comap_symm_eq g.toRingEquiv h').symm.trans
    (PPlace.comap_symm_eq g.toRingEquiv (w := w j) rfl)

theorem sections1815 (sp : Split E p) (w : ι ≃ PPlace E p) (g : Gal(E/ℚ)) :
    ∃ D : ι → ZMod p → 𝓞 E, (∀ i, D i 0 = 0) ∧
      (∀ i j a, coord sp (w j) g (D i a) = if i = j then a else 0) ∧
      ∀ i a (σ : E →+* ℂ), ‖σ (D i a)‖ ≤ fieldCost E * p := by
  let P := fun i => primeAt (w i) g
  have cp : Pairwise (Function.onFun IsCoprime P) := by
    intro i j h
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact ((w i).val.comap g.toRingHom).isMaximal.coprime_of_ne
      ((w j).val.comap g.toRingHom).isMaximal ((distinct1815 w g).ne h)
  let t := fun (i : ι) (a : ZMod p) (j : ι) => if i = j then (a.val : 𝓞 E) else 0
  choose z hz using fun i a => Ideal.exists_forall_sub_mem_ideal cp (t i a)
  have hp := (Fact.out : p.Prime).pos
  let m := rational E p hp
  let d := fun i a => boundedDigit m (reduce m (z i a))
  have hd (i : ι) (a : ZMod p) (j : ι) :
      coord sp (w j) g (d i a) = if i = j then a else 0 := by
    have red : reduce m (d i a) = reduce m (z i a) := digit_class m _
    have dv : (p : 𝓞 E) ∣ d i a - z i a :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp red)
    obtain ⟨b,hb⟩ := dv
    have he := congrArg (coord sp (w j) g) hb
    rw [map_sub,map_mul,map_natCast,ZMod.natCast_self,zero_mul,sub_eq_zero] at he
    have hh := (coord_zero sp (w j) g _).mpr (hz i a j)
    rw [map_sub,sub_eq_zero] at hh
    rw [he,hh]
    by_cases e : i = j <;> simp [t,e]
  refine ⟨fun i a => if a = 0 then 0 else d i a,fun i => by simp,?_,?_⟩
  · intro i j a
    by_cases ha : a = 0
    · simp [ha]
    · simpa only [ite_eq_right ha] using hd i a j
  · intro i a σ
    by_cases ha : a = 0
    · simpa [ha] using mul_nonneg (zero_le_one.trans (fieldCost_ge E)) (Nat.cast_nonneg (α:=ℝ) p)
    · simpa only [ite_eq_right ha] using digit_bound m hp (dvd_refl _) (reduce m (z i a)) σ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.distinct1815
#print axioms Erdos366.Skeleton.Neutral.sections1815
