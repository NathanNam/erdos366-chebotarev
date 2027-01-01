import CostOrbitNorm

/-! Express the two determinant triples at each prime by the p-adic average of their product. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {x y : E}

theorem cost_det (p : Nat.Primes) (x y : E) (f : Flag) :
    detAt f x y p = heightAt x y p - placeMean p (detValue x y (f.i,f.j)) := by
  simp only [detAt,detValue,heightAt,placeMean,mul_sub,sum_sub_distrib]

private def rowOf (f : Flag) : ℤ × ℤ := (f.i,f.j)

private theorem row_spec (r : ↥shortLines) :
    rowOf (shortRepresentative r.val r.property) = r.val :=
  (shortLines_realized r.val r.property).choose_spec.1

private theorem row_repr {f : Flag} (h : f ∈ shortList) :
    ∃ r : ↥shortLines, f = shortRepresentative r.val r.property ∧ rowOf f = r.val := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  exact ⟨r,rfl,row_spec _⟩

private theorem row_injective (n : ℤ) :
    Set.InjOn rowOf ↑(shortList.filter (fun f => f.form = n)) := by
  intro f hf g hg he
  obtain ⟨a,ha,ea⟩ := row_repr (mem_filter.mp hf).1
  obtain ⟨b,hb,eb⟩ := row_repr (mem_filter.mp hg).1
  have hab : a=b := Subtype.ext (ea.symm.trans (he.trans eb))
  subst b
  exact ha.trans hb.symm

private theorem row_image (n : ℤ) :
    (shortList.filter (fun f => f.form = n)).image rowOf =
      shortLines.filter (fun r => lineForm r = n) := by
  ext r
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    obtain ⟨q,_,he⟩ := row_repr (mem_filter.mp hf).1
    exact mem_filter.mpr ⟨he.symm ▸ q.property,(mem_filter.mp hf).2⟩
  · intro h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    let q : ↥shortLines := ⟨r,hr⟩
    have hs := row_spec q
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨q,mem_attach ..,rfl⟩,?_⟩,hs⟩
    change lineForm (rowOf (shortRepresentative q.val q.property)) = n
    rw [hs]
    exact he

theorem cost_short_total (p : Nat.Primes) (x y : E) (n : ℤ) :
    partAt n x y p =
      ∑ r ∈ shortLines.filter (fun r => lineForm r = n),
        (heightAt x y p - placeMean p (detValue x y r)) := by
  rw [partAt,← row_image,sum_image (row_injective n)]
  exact sum_congr rfl fun f _ => cost_det p x y f

theorem cost_short_triple (hn : Nonrational x y) (p : Nat.Primes) {n : ℤ} {r s t : ℤ × ℤ}
    (h : shortLines.filter (fun r => lineForm r = n) = {r,s,t})
    (h1 : r ∉ ({s,t}:Finset (ℤ × ℤ))) (h2 : s ∉ ({t}:Finset (ℤ × ℤ))) :
    partAt n x y p =
      3*heightAt x y p -
        placeMean p (detValue x y r * detValue x y s * detValue x y t) := by
  have ne (a : ℤ × ℤ) (ha : a ∈ ({r,s,t}:Finset (ℤ × ℤ))) : detValue x y a ≠ 0 :=
    detValue_ne hn (mem_filter.mp (h.symm ▸ ha)).1
  rw [cost_short_total p x y,h,sum_insert h1,sum_insert h2,sum_singleton,
    placeMean_mul p (mul_ne_zero (ne r (by simp)) (ne s (by simp))) (ne t (by simp)),
    placeMean_mul p (ne r (by simp)) (ne s (by simp))]
  ring

end
end Global366
#print axioms Global366.cost_det
#print axioms Global366.cost_short_total
#print axioms Global366.cost_short_triple
