import SK1493Select
import SK228Widths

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (q r : Factors1493 d pr G) (M : Rows d) (h : Fin (Count d) → ℝ)

def untouched1493 (c : Alphabet d) : ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ =>
    -(Module.finrank ℚ E : ℝ) * reserveDepth d p₀ G)) c

omit [IsGalois ℚ E] in
theorem sumUntouched1493 :
    ∑ j, selectedWidth187 d p₀ G (reserveRows187 d) j =
    ∑ c, untouched1493 (G:=G) d p₀ c := by
  rw [fixed212 d p₀ G _ (reserveBij187 d)]
  simp only [untouched1493,Alphabet,Letters,Tail,Current,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_sum,Nat.cast_add]
  ring

def rotated1493 : Prop :=
  ∃ e : Fin r.p.A × Alphabet d ≃ Fin q.p.A × Fin (Count d),
    (∀ z, r.p.floor z.1 = q.p.floor (e z).1 + h (e z).2) ∧
    ∀ l z, r.width l z.1 + untouched1493 (G:=G) d p₀ z.2 =
      q.width l (e z).1 + selectedWidth187 d p₀ G M (e z).2

omit [IsGalois ℚ E] in
theorem rotate1493 (hr : rotated1493 d p₀ pr q r M h) (l : ℕ) :
    linear203 (tariff1493 d q.p p₀ M (q.width l)) 0
      (fun z => q.p.floor z.1 + h z.2) =
    linear203 (tariff1493 d r.p p₀ (reserveRows187 d) (r.width l)) 0
      (fun z => r.p.floor z.1 + (0 : Fin (Count d) → ℝ) z.2) := by
  obtain ⟨e,hf,hw⟩ := hr
  let Z := untouched1493 (G:=G) d p₀
  let R := selectedWidth187 d p₀ G (reserveRows187 d)
  have left := normalized1493 (fun a c => r.width l a + Z c)
    (fun a _ => r.p.floor a)
  have right := normalized1493 (fun a j => r.width l a + R j)
    (fun a _ => r.p.floor a)
  rw [Fintype.card_fin] at left
  simp only [Fintype.card_fin] at right
  have sums (a : Fin r.p.A) : (∑ c, r.p.floor a * (r.width l a + Z c)) =
      ∑ j, r.p.floor a * (r.width l a + R j) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, R, Z, sumUntouched1493]
  simp only [Pi.zero_apply,add_zero]
  refine Eq.trans ?_ ((left.trans (congrArg (· / (r.p.A:ℝ))
    (Finset.sum_congr rfl (fun a _ => sums a)))).trans right.symm)
  unfold linear203
  refine congrArg (fun x : ℝ => 0 + x) (Fintype.expect_equiv e _ _ ?_).symm
  intro z
  dsimp only [tariff1493,Z]
  rw [hf,hw]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.untouched1493
#print axioms Erdos366.Skeleton.Neutral.sumUntouched1493
#print axioms Erdos366.Skeleton.Neutral.rotated1493
#print axioms Erdos366.Skeleton.Neutral.rotate1493
