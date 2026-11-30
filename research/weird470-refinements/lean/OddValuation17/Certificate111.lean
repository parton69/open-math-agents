import OddValuation17.Certificate110

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk888 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D (E (J 565 D) D)) (E (J 595 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 601 D) D)) (E (J 633 D) D)) D) D) D) D) (E (J 911 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 749 D) D)) (E (J 803 D) D)) D) D) D) D) (E (J 1307 D) D)) (E (J 1513 D) D)) D) D) D)) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 913 D) D)) (E (J 993 D) D)) D) D) D) D) (E (J 1899 D) D)) (E (J 2367 D) D)) D) D) (E (J 11061 D) D))) D)) D) D) D) D) D) D) (E (J 147 (P (P (P (P (P (P (P D D) D) (E (J 2643 D) D)) D) D) (E (J 7881 D) D)) (E (J 25931 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk888 : (State.search 15631 20520 113 3).Closed :=
  checkCertificate_sound cert_chunk888 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk889 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 111 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 117 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 465 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) D) (E (J 243 D) D)) D) D) (E (J 377 D) D)) (E (J 475 D) D)) D) D) (E (J 4741 D) D))) D)) (E (J 55 (P (P (P (P (P (P (P (P D (E (J 261 D) D)) D) (E (J 335 D) D)) D) D) (E (J 651 D) D)) (E (J 1011 D) D)) D)) D)) D) (E (J 65 (P (P (P (P D (E (J 617 D) D)) (E (J 807 D) D)) D) (E (J 2443 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk889 : (State.search 5929 7581 37 4).Closed :=
  checkCertificate_sound cert_chunk889 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk890 : Certificate := (E (J 19 (P (P (P (P (P (S (State.search 539 684 31 4) chunk887) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 15631 20520 113 3) chunk888) D) (E (J 155 (P (P (P (P D (E (J 3455 D) D)) D) D) (E (J 17707 D) D))) D)) (E (J 159 (P (P (P D D) (E (J 8363 D) D)) D)) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 227 D) D)) D) D) (E (J 279 D) D)) D) (E (J 337 D) D)) D) D) (E (J 515 D) D)) (E (J 643 D) D)) D) (E (J 1381 D) D)) D)) (E (J 67 D) D))) D) D) (E (J 143 (P (P (P (P (P (P D D) D) (E (J 3577 D) D)) (E (J 5231 D) D)) D) D)) (E (J 195 D) (E (J 199 D) D)))) D)) (E (J 23 (P (P (P (P (P (P (S (State.search 5929 7581 37 4) chunk889) D) D) (E (J 97 D) D)) (E (J 123 D) (E (J 145 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P D (E (J 67 D) D)) D) D) (E (J 105 D) D)) (E (J 135 D) D)) D) D)) (E (J 23 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk890 : (State.power 49 57 11 1 4).Closed :=
  checkCertificate_sound cert_chunk890 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk891 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 55 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 95 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 127 D) D)) (E (J 149 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) (E (J 213 D) D)) D) (E (J 363 D) D)) (E (J 609 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk891 : (State.search 228781 288000 31 3).Closed :=
  checkCertificate_sound cert_chunk891 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk892 : Certificate := (E (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 99 D) D)) (E (J 113 D) D)) D) D)) D) D) D)) (E (S (State.search 228781 288000 31 3) chunk891) D)) D) D) (E (P (P (P D (E (P D (E (J 41 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk892 : (State.power 343 400 23 1 4).Closed :=
  checkCertificate_sound cert_chunk892 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk893 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 145 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 261 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 179 D) D)) D) D) (E (J 313 D) D)) D) (E (J 801 D) D)) (E (J 7133 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk893 : (State.search 202027 256000 37 3).Closed :=
  checkCertificate_sound cert_chunk893 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk894 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 63 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) (E (J 211 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 277 D) D)) D) (E (J 599 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk894 : (State.search 188993 240000 41 3).Closed :=
  checkCertificate_sound cert_chunk894 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk895 : Certificate := (P (P (P (P (P (S (State.search 188993 240000 41 3) chunk894) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 969 D) D)) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 225 D) D)) D) D) (E (J 293 D) D)) (E (J 331 D) D)) D) (E (J 457 D) D)) D) D) (E (J 1343 D) D)) (E (J 5067 D) D))) (E (J 61 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk895 : (State.search 188993 240000 31 3).Closed :=
  checkCertificate_sound cert_chunk895 _ (by decide +kernel)

end OddValuation17
