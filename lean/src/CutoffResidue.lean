import CutoffChoice

/-! The source supplies O(e*j*(n+1)*k) residue lines of limiting
cost O((1+n/k)^2) apiece. These two bounds must be uniform in k. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K}
  {n r t m j M k : ℕ} {B C T A H η : ℝ}

theorem residue_scale (p V e : ℝ) (j k n : ℕ) (hn : 0 < n) (hk : 0 < k) :
    p*e*j*((n:ℝ)+1)*k * (V*(1+(n:ℝ)/k)^2) =
      residueRate (p*V) j k n * (e*(n:ℝ)^3) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold residueRate
  field_simp

theorem residue_under (D : ℕ → Inputs x y P S L n) (v : S → ℝ)
    {p V : ℝ} (hV : 0 ≤ V) (hn : 0 < n) (hk : 0 < k)
    (hcount : (Fintype.card S:ℝ) ≤ p * Module.finrank ℚ K * j * ((n:ℝ)+1) * k)
    (hlim : ∀ a, Tendsto (fun l => (D l).mesh.value ((D l).scalar a)) atTop (𝓝 (v a)))
    (hcost : ∀ a, v a ≤ V*(1+(n:ℝ)/k)^2) :
    Under (fun l => residue (D l).build.data (Module.finrank ℚ K) (fieldDisc K))
      (residueRate (p*V) j k n) (cubic K n) := by
  have hf : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hl : Tendsto (fun l => residue (D l).build.data (Module.finrank ℚ K) (fieldDisc K))
      atTop (𝓝 (∑ a, v a)) := by
    change Tendsto (fun l => ∑ a, (D l).mesh.value ((D l).scalar a)) atTop _
    exact tendsto_finsetSum _ (fun a _ => hlim a)
  apply under_of_limit hl _ (by unfold cubic; positivity)
  refine (sum_le_sum (s:=univ) fun a _ => hcost a).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,cubic,← residue_scale p V _ j k n hn hk]
  exact mul_le_mul_of_nonneg_right hcount (by positivity)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms residue_scale
#print axioms residue_under
