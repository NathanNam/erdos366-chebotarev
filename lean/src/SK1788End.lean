import SK1786End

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


open WindowPrice
open scoped NumberField
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
omit [IsGalois ℚ E]
variable (sys : System E) (pr : Finset Nat.Primes) (q : ∀ G : ℕ, Plan d G)
    (u : ∀ G : ℕ, Appendix1784 d (q G))

theorem merge1788 {x y : ℝ} {k G : ℕ} (hg : 2 ≤ G)
    (h : |x| ≤ tiny (k+1) G) (hd : |y-x| ≤ tiny (k+1) G) : |y| ≤ tiny k G := by
  have hG : (2:ℝ) ≤ G := by exact_mod_cast hg
  have h₀ : 0 < (G:ℝ) := by linarith
  calc
    |y| = |y-x+x| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hd h
    _ = 2 / ((G:ℝ)^k * G) := by unfold tiny; rw [pow_succ,← add_div]; norm_num
    _ ≤ tiny k G := by
      unfold tiny
      rw [← div_div]
      exact div_le_iff₀ h₀ |>.mpr (by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by simpa using hG) (by positivity))

theorem reserve1788 (h : priorReserve d sys pr q)
    (hc : ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∃ e : ℝ,
      cheap1785 d (q G) (u G) sys.C sys.v₀ 0 e ∧
      (Fintype.card (Padded d ⊕ Coord n S):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G) :
    priorReserve d sys pr (fun G => augment1784 d (q G) (u G)) := by
  constructor
  · intro k
    filter_upwards [h.1 (k+1), hc (k+1), eventually_ge_atTop 2,h.1 k] with G prev extra hg old
    intro l hl hu
    obtain ⟨e,pay,small⟩ := extra
    obtain ⟨base,other,_⟩ := prev l hl hu
    refine ⟨merge1788 hg base ((augmentedPrior1786 d (q G) (u G) (onX d) sys pr l pay).trans small),
      merge1788 hg other ((augmentedPrior1786 d (q G) (u G) _ sys pr l pay).trans small),?_⟩
    intro b hb v
    rw [spare1784]
    exact (old l hl hu).2.2 b hb v
  · intro a₀ ha ε he
    filter_upwards [h.2 a₀ ha ε he] with G old
    intro b hb v
    rw [spare1784]
    exact old b hb v

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.merge1788
#print axioms Erdos366.Skeleton.Neutral.reserve1788
