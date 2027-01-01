import ComponentArch

/-! A cyclotomic cluster is closed under every Galois partner. Two
comparisons with the same orders on that cluster have exactly equal
archimedean cost when each comparison is ordered outside that cluster.
In particular one may set the exterior clusters to zero to compute
this cost, even if the incoming packet orders there are positive. -/
namespace Global366.SlotEnergy.Component
open NumberField GainLink.Packet Finset
open scoped Classical ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {M : ℕ} {w : E}

theorem partner_root (hM : 0 < M) (hw : w^M = 1) (φ : E →+* ℂ) (g : Aut E) :
    partner φ g w = (g w)⁻¹ := by
  have hp : (φ (g w))^M = 1 := by rw [← map_pow,← map_pow,hw,map_one,map_one]
  have hn := Complex.norm_eq_one_of_pow_eq_one hp hM.ne'
  have h0 : φ (g w) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  apply φ.injective
  rw [partner_spec,ComplexEmbedding.conjugate_coe_eq,map_inv₀]
  apply mul_right_cancel₀ h0
  rw [Complex.conj_mul',hn,Complex.ofReal_one,one_pow,inv_mul_cancel₀ h0]

def cluster (w v : E) (g : Aut E) : Prop := g w = v ∨ g w = v⁻¹

theorem cluster_partner (hM : 0 < M) (hw : w^M = 1) (φ : E →+* ℂ) (g : Aut E) (v : E) :
    cluster w v (partner φ g) ↔ cluster w v g := by
  unfold cluster
  rw [partner_root hM hw,inv_eq_iff_eq_inv,inv_inj,or_comm]

def within (w v : E) (a : Profile (Aut E)) : Profile (Aut E) :=
  fun g u => if cluster w v g then a g u else 0

def contribution (D : Mesh) (φ : E →+* ℂ) (g : Aut E) (p : Profile (Aut E)) :=
  labelGrid D.N D.z (gridValues D.z p g)
    (if partner φ g = g then (fun _ => 0) else gridValues D.z p (partner φ g))

theorem contribution_eq (D : Mesh) (φ : E →+* ℂ) (g : Aut E) {p q : Profile (Aut E)}
    (h : p g = q g) (ht : p (partner φ g) = q (partner φ g)) :
    contribution D φ g p = contribution D φ g q := by
  unfold contribution gridValues
  rw [h,ht]

def loss (D : Mesh) (a b : Profile (Aut E)) :=
  D.A a + D.A b - (D.A (lower a b) + D.A (upper a b))

theorem cluster_loss (hM : 0 < M) (hw : w^M = 1) (v : E) (D : Mesh)
    (a b : Profile (Aut E)) (he : ∀ g, ¬cluster w v g → ∀ u, a g u ≤ b g u) :
    loss D a b = loss D (within w v a) (within w v b) := by
  unfold loss Mesh.A archGrid
  rw [← add_div, ← add_div, ← sub_div, ← add_div, ← add_div, ← sub_div]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun φ _ => ?_
  unfold archEmbedding
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  let f := contribution D φ g
  let A := within w v a
  let B := within w v b
  change f a + f b - (f (lower a b) + f (upper a b)) =
    f A + f B - (f (lower A B) + f (upper A B))
  have feq (p q : Profile (Aut E)) (h : p g = q g)
      (h' : p (partner φ g) = q (partner φ g)) : f p = f q :=
    contribution_eq D φ g h h'
  by_cases hg : cluster w v g
  · have hg' := (cluster_partner hM hw φ g v).mpr hg
    have ha (p : Profile (Aut E)) : f p = f (within w v p) :=
      feq _ _ (by funext u; simp [within,hg]) (by funext u; simp [within,hg'])
    have hl : f (lower a b) = f (lower A B) := by
      apply feq <;> funext u <;> simp [lower,A,B,within,hg,hg']
    have hu : f (upper a b) = f (upper A B) := by
      apply feq <;> funext u <;> simp [upper,A,B,within,hg,hg']
    rw [hl,hu,ha a,ha b]
  · have hg' := mt (cluster_partner hM hw φ g v).mp hg
    have z (p q : Profile (Aut E)) (h : ∀ u, p g u ≤ q g u)
        (h' : ∀ u, p (partner φ g) u ≤ q (partner φ g) u) :
        f p + f q - (f (lower p q) + f (upper p q)) = 0 := by
      have hl : f (lower p q) = f p := by
        apply feq
        · exact funext fun u => min_eq_left (h u)
        · exact funext fun u => min_eq_left (h' u)
      have hu : f (upper p q) = f q := by
        apply feq
        · exact funext fun u => max_eq_right (h u)
        · exact funext fun u => max_eq_right (h' u)
      rw [hl,hu,sub_self]
    rw [z a b (he _ hg) (he _ hg'), z A B (by simp [A,B,within,hg]) (by simp [A,B,within,hg'])]

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.partner_root
#print axioms Global366.SlotEnergy.Component.cluster_partner
#print axioms Global366.SlotEnergy.Component.cluster_loss
