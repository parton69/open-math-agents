import OddValuation17.Certificate101

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk816 : Certificate := (P (P (P (S (State.search 19159 24624 47 3) chunk815) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 151 D) D)) (E (J 155 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 203 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 287 D) D)) D) D) D) (E (J 389 D) D)) D) D) (E (J 565 D) D)) D) (E (J 859 D) D)) D) D) (E (J 7251 D) D))) (E (J 75 D) D))) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 359 D) D)) D) (E (J 419 D) D)) D) D) D) (E (J 683 D) D)) D) D) (E (J 1517 D) D)) D) (E (J 17621 D) D))) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk816 : (State.search 19159 24624 41 3).Closed :=
  checkCertificate_sound cert_chunk816 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk817 : Certificate := (P (P (P (P (P (S (State.search 19159 24624 41 3) chunk816) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) (E (J 231 D) D)) D) D) (E (J 243 D) D)) D) (E (J 253 D) D)) D) D) (E (J 269 D) D)) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) D) D) (E (J 345 D) D)) (E (J 357 D) D)) D) D) (E (J 405 D) D)) D) (E (J 449 D) D)) D) D) D) D) D) D) (E (J 797 D) D)) D) (E (J 1073 D) D)) (E (J 1311 D) D)) D) (E (J 2481 D) D)) (E (J 4705 D) D)) D)) (E (J 105 D) D))) D) D) (E (J 199 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1425 D) D)) D) (E (J 1595 D) D)) (E (J 1697 D) D)) D) (E (J 1959 D) D)) D) D) D) D) D) (E (J 3903 D) D)) D) D) D) D) D)) (E (J 249 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk817 : (State.search 19159 24624 31 3).Closed :=
  checkCertificate_sound cert_chunk817 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk818 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 111 D) D)) D) D)) (E (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk818 : (State.search 15827 20520 83 3).Closed :=
  checkCertificate_sound cert_chunk818 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk819 : Certificate := (P (P (P (P (P (S (State.search 15827 20520 83 3) chunk818) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 311 D) D)) D) D) (E (J 413 D) D)) D) (E (J 551 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk819 : (State.search 15827 20520 73 3).Closed :=
  checkCertificate_sound cert_chunk819 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk820 : Certificate := (P (P (P (S (State.search 15827 20520 73 3) chunk819) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) (E (J 147 D) D)) D) D) (E (J 155 D) D)) D) (E (J 161 D) D)) D) D) D) D) D) D) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) (E (J 239 D) D)) D) (E (J 265 D) D)) D) D) D) (E (J 351 D) D)) D) D) (E (J 491 D) D)) D) (E (J 697 D) D)) D) D) (E (J 2453 D) D)) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 247 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 341 D) D)) D) D) D) (E (J 497 D) D)) D) D) (E (J 827 D) D)) D) (E (J 1651 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk820 : (State.search 15827 20520 67 3).Closed :=
  checkCertificate_sound cert_chunk820 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk821 : Certificate := (P (P (P (P (S (State.search 15827 20520 67 3) chunk820) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) D) (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) (E (J 241 D) D)) D) (E (J 257 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 409 D) D)) D) (E (J 481 D) D)) (E (J 529 D) D)) D) (E (J 675 D) D)) D) D) D) (E (J 1767 D) D)) D) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) D) (E (J 197 D) D)) D) D) (E (J 205 D) D)) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 249 D) D)) (E (J 255 D) D)) D) D) (E (J 279 D) D)) D) (E (J 299 D) D)) D) D) D) D) D) D) (E (J 419 D) D)) D) (E (J 485 D) D)) (E (J 529 D) D)) D) (E (J 653 D) D)) (E (J 745 D) D)) D) (E (J 1069 D) D)) D) D) D) (E (J 52677 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk821 : (State.search 15827 20520 59 3).Closed :=
  checkCertificate_sound cert_chunk821 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk822 : Certificate := (P (P (P (P (P (P (S (State.search 15827 20520 59 3) chunk821) D) D) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 233 D) D)) (E (J 235 D) D)) D) (E (J 241 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) (E (J 281 D) D)) D) D) (E (J 299 D) D)) D) (E (J 313 D) D)) D) D) (E (J 337 D) D)) D) D) (E (J 369 D) D)) (E (J 381 D) D)) D) D) D) D) (E (J 467 D) D)) (E (J 491 D) D)) D) D) (E (J 587 D) D)) D) (E (J 683 D) D)) D) D) D) D) D) D) (E (J 2013 D) D)) D) (E (J 5721 D) D)) (E (J 205061 D) D))) D)) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 451 D) D)) D) D) D) D) D) (E (J 517 D) D)) (E (J 531 D) D)) D) (E (J 561 D) D)) (E (J 579 D) D)) D) D) D) D) (E (J 695 D) D)) (E (J 727 D) D)) D) D) (E (J 845 D) D)) D) D) (E (J 1025 D) D)) D) (E (J 1205 D) D)) D) D) (E (J 1675 D) D)) D) D) (E (J 2895 D) D)) (E (J 3891 D) D)) D) D)) (E (J 153 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk822 : (State.search 15827 20520 47 3).Closed :=
  checkCertificate_sound cert_chunk822 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk823 : Certificate := (P (P (P (P (P (P (S (State.search 833 1026 31 4) chunk810) (S (State.power 833 1026 29 1 3) chunk813)) D) D) (E (J 25 (P (P (S (State.search 19159 24624 31 3) chunk817) (E (J 351 D) (E (J 593 D) D))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 539 D) D)) D)) D) D) (E (J 61 (P (P (P D (E (J 705 D) D)) D) D)) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) (E (J 119 D) D)) D) D) (E (J 313 D) D)) (E (J 977 D) D))) (E (J 27 D) D)))) D) (E (J 35 (P (P (P (P (P (S (State.search 15827 20520 47 3) chunk822) D) (E (J 199 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1867 D) D)) D) D) D) D) D) (E (J 3549 D) D)) D) D) D) D) D)) (E (J 221 D) D))) (E (J 255 D) (E (J 299 D) D))) D) (E (J 749 D) (E (J 1611 D) D)))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 419 D) D)) (E (J 783 D) D)) D)) (E (J 39 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk823 : (State.search 833 1026 19 4).Closed :=
  checkCertificate_sound cert_chunk823 _ (by decide +kernel)

end OddValuation17
