import OddCofactor15.Certificate006
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk56 : Certificate := (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 181 D) D)) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) D) D) (E (J 229 D) D)) (E (J 235 D) D)) D) D) (E (J 255 D) D)) D) (E (J 273 D) D)) D) D) D) D) D) D) (E (J 371 D) D)) D) (E (J 421 D) D)) (E (J 453 D) D)) D) (E (J 541 D) D)) (E (J 603 D) D)) D) (E (J 799 D) D)) D) D) D) (E (J 2991 D) (E (J 4771 D) D))) D)) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 395 D) D)) (E (J 411 D) D)) D) D) (E (J 477 D) D)) D) (E (J 539 D) D)) D) D) D) D) D) D) (E (J 1127 D) D)) D) (E (J 1769 D) D)) (E (J 2529 D) D)) D) (E (J 27925 D) D))) (E (J 103 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk56 : (State.power 95 120 23 1 2).Closed :=
  checkCertificate_sound cert_chunk56 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk57 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 135 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 95 D) D)) D) D) (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 229 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 165 D) D)) D) D) (E (J 269 D) D)) D) (E (J 561 D) D)) (E (J 1485 D) D))) (E (J 41 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk57 : (State.search 1805 2286 37 3).Closed :=
  checkCertificate_sound cert_chunk57 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk58 : Certificate := (P (P (P (P (S (State.search 1805 2286 37 3) chunk57) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 141 D) D)) D) D) (E (J 163 D) D)) (E (J 175 D) D)) D) (E (J 205 D) D)) D) D) (E (J 291 D) D)) (E (J 347 D) D)) D) D) (E (J 1001 D) D)) D)) (E (J 53 D) D))) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 179 D) D)) D) (E (J 201 D) D)) D) D) (E (J 253 D) D)) (E (J 281 D) D)) D) (E (J 367 D) D)) D) D) (E (J 783 D) D)) (E (J 1369 D) D)) D)) (E (J 59 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk58 : (State.search 1805 2286 29 3).Closed :=
  checkCertificate_sound cert_chunk58 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk59 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (S (State.search 95 120 41 3) chunk53) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (J 157 D) (E (J 169 D) D))) D) (E (J 227 D) (E (J 257 D) D))) (E (J 303 D) (E (J 367 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) (E (J 269 D) D)) (E (J 385 D) D)) D) D))) D) D) (S (State.power 95 120 31 1 2) chunk54)) (S (State.power 95 120 29 1 2) chunk55)) D) D) (S (State.power 95 120 23 1 2) chunk56)) D) (E (P (P (P (P (S (State.search 1805 2286 29 3) chunk58) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 439 D) D)) (E (J 457 D) D)) D) D) D) D) (E (J 583 D) D)) (E (J 621 D) D)) D) D) (E (J 783 D) D)) D) (E (J 965 D) D)) D) D) D) D) D) D) (E (J 14509 D) D))) (E (J 139 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 163 D) D)) D) (E (J 237 D) D)) D)) D) (E (J 39 (P (P (P (P (P D D) (E (J 279 D) D)) D) (E (J 609 D) D)) (E (J 1867 D) D))) D)) D) D) (E (J 49 (P D D)) D)) (E (J 55 D) D)) D) D) (E (J 113 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk59 : (State.power 5 6 19 1 3).Closed :=
  checkCertificate_sound cert_chunk59 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk60 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) (E (J 67 D) D))) (E (P (P D D) (E (J 67 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E D (E (J 69 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 117 D) (E (J 123 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk60 : (State.search 85 108 47 3).Closed :=
  checkCertificate_sound cert_chunk60 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk61 : Certificate := (P (P (P (S (State.search 85 108 47 3) chunk60) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) D))) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 111 D) (E (J 115 D) D))) (E (J 119 D) (E (J 123 D) D))) D) D) (E (J 153 D) (E (J 161 D) D))) D) D) (E (J 239 D) (E (J 269 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 275 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) (E (J 87 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 99 D) (E (J 101 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 127 D) (E (J 131 D) D))) (E (J 137 D) (E (J 143 D) D))) D) D) (E (J 185 D) (E (J 197 D) D))) D) D) (E (J 327 D) (E (J 383 D) D))) D) (E (J 897 D) (E (J 1703 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 137 D) D)) (E (J 149 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 405 D) D)) D) (E (J 1871 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk61 : (State.search 85 108 41 3).Closed :=
  checkCertificate_sound cert_chunk61 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk62 : Certificate := (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) (E (J 105 D) D))) D) (E (J 111 D) (E (J 113 D) D))) D) D) (E (J 125 D) (E (J 129 D) D))) (E (J 131 D) (E (J 135 D) D))) D) (E (J 149 D) (E (J 153 D) D))) D) D) (E (J 189 D) (E (J 199 D) D))) (E (J 211 D) (E (J 225 D) D))) D) D) (E (J 351 D) (E (J 401 D) D))) D) D) (E (J 2081 D) (E (J 26773 D) D)))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 219 D) D)) (E (J 249 D) D)) D) D) (E (J 469 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk62 : (State.power 85 108 37 1 2).Closed :=
  checkCertificate_sound cert_chunk62 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk63 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 257 D) (E (J 269 D) D))) D) D) (E (J 351 D) (E (J 375 D) D))) (E (J 405 D) (E (J 439 D) D))) D) (E (J 609 D) (E (J 705 D) D))) D) D) (E (J 5183 D) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 233 D) D)) D) D) (E (J 287 D) D)) D) (E (J 349 D) D)) D) D) (E (J 543 D) D)) (E (J 685 D) D)) D) (E (J 1585 D) D)) D)) (E (J 63 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk63 : (State.power 85 108 31 1 2).Closed :=
  checkCertificate_sound cert_chunk63 _ (by decide +kernel)

end OddCofactor15
