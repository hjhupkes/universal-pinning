import Pinning.Profiles

set_option autoImplicit false
namespace Pinning.Lattice
noncomputable section

def lowGammaNumerator (b u : ℝ) :=
  -f'' b u*u*(b-(2/3)*(1+b)*u+u^2/2)+f' b u*(1-u)*(u-b)

def highMSquaredNumerator (b : ℝ) :=
  (121/100)*(b^3*(2-b)+(1-2*b))-b*(2-b)*(1-b)

end
end Pinning.Lattice
