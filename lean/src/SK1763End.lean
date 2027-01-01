import SK1751End
import SK1753End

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


open Erdos366.QuotientTerm
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem joint1763 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : 1 ≤ C) (K : ℝ) :
    ∃ (A : ℝ) (m : ℕ), 0 < A ∧ ∀ᶠ G : ℕ in atTop,
      ∀ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G),
      sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide D₀ G cap), t.length < G → ∀ j : Fin (G^2),
      let q := separated1598 d (retain1595 d Y₀ (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)
      oldBands d q A m ∧ heights d q A := by
  obtain ⟨A,m,hA,old⟩ := oldBands1751 d sys p₀ pr cap Z C shape current hc
  obtain ⟨B,_,high⟩ := selected1753 d sys p₀ pr cap Z C shape current seq K
  refine ⟨max A B,m,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [old,high] with G bands height r hk t ht j q
  constructor
  · obtain ⟨count,range⟩ := bands r t ht j
    refine ⟨count.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),?_⟩
    intro a z hz
    obtain ⟨gap,lo,hi⟩ := range a z hz
    exact ⟨gap,(one_div_le_one_div_of_le hA (le_max_left _ _)).trans lo,
      hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.log_natCast_nonneg _) _))⟩
  · intro a c z b σ
    have h := height r hk t ht j a c z b σ
    have step := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right A B)
      (by positivity : 0 ≤ (G:ℝ)^100))
    exact ⟨h.1.trans step,fun l => (h.2 l).trans step⟩

theorem firstShape1763 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : 1 ≤ C) (K : ℝ)
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (q : ∀ G : ℕ, Plan d G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
      sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧ t.length < G ∧
      q G = separated1598 d (retain1595 d Y₀
        (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)) :
    ∃ (A : ℝ) (m : ℕ), 0 < A ∧ ∀ᶠ G : ℕ in atTop,
      currentBands d (q G) ∧ oldBands d (q G) A m ∧ separates d (q G) ∧ heights d (q G) A := by
  obtain ⟨A,m,hA,bound⟩ := joint1763 d sys p₀ pr cap Z C shape current seq hc K
  refine ⟨A,m,hA,?_⟩
  filter_upwards [bound,live] with G est witness
  obtain ⟨r,t,j,hk,ht,eq⟩ := witness
  rw [eq]
  let p := (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p
  obtain ⟨bands,height⟩ := est r hk t ht j
  exact ⟨cur p rfl,bands,separates1598 d (retain1595 d Y₀ p),height⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1763
#print axioms Erdos366.Skeleton.Neutral.firstShape1763
