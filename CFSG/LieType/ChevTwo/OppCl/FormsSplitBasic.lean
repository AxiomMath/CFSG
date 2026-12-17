module

public import CFSG.LieType.ChevTwo.OppCl.Defs

public section

namespace CFSG.LieType.ChevTwo.OppCl.FS

open CFSG.LieType.BorelTits

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem semilin_sum {r : Equiv.Perm V} (hr : r ∈ semilinGroup F V) {ι : Type*}
    (s : Finset ι) (f : ι → V) : r (∑ i ∈ s, f i) = ∑ i ∈ s, r (f i) := by
  exact map_sum (AddMonoidHom.mk' (fun v : V => r v) hr.1) f s

theorem β_sum_right (Φ : ReflForm F V) {ι : Type*} (s : Finset ι) (u : V) (f : ι → V) :
    Φ.β u (∑ i ∈ s, f i) = ∑ i ∈ s, Φ.β u (f i) := by
  exact map_sum (AddMonoidHom.mk' (Φ.β u) (Φ.add_right u)) f s

theorem β_sum_left (Φ : ReflForm F V) {ι : Type*} (s : Finset ι) (f : ι → V) (v : V) :
    Φ.β (∑ i ∈ s, f i) v = ∑ i ∈ s, Φ.β (f i) v := by
  exact map_sum (AddMonoidHom.mk' (fun x => Φ.β x v) (fun a b => Φ.add_left a b v)) f s

end CFSG.LieType.ChevTwo.OppCl.FS
