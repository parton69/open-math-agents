import OddCofactor15.Certificate012
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk104 : Certificate := (P (P (P (P (P (P (S (State.search 25 31 41 4) chunk96) D) (E (P (P (S (State.search 925 1178 43 3) chunk97) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 1331 D) D))) (E (J 45 D) D))) D) (E (P (P (P D (E (P D D) D)) (E (J 45 (P D (E (J 24649 D) D))) D)) D) D))) D) D) (E (P (P (S (State.search 775 992 37 3) chunk100) D) D) (E (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) D))) (E (P (P (P (S (State.search 725 930 37 3) chunk103) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 589 D) D)) D) D) D) D) (E (J 709 D) D)) (E (J 741 D) D)) D) D) (E (J 863 D) D)) D) D) (E (J 1051 D) D)) D) (E (J 1243 D) D)) D) D) (E (J 1749 D) D)) D) D) (E (J 3127 D) D)) (E (J 4319 D) D)) D) D)) (E (J 167 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (J 171 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk104 : (State.search 25 31 29 4).Closed :=
  checkCertificate_sound cert_chunk104 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk105 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk105 : (State.search 575 744 73 3).Closed :=
  checkCertificate_sound cert_chunk105 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk106 : Certificate := (P (P (P (S (State.search 575 744 73 3) chunk105) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 247 D) D)) D) (E (J 289 D) D)) D) D) (E (J 413 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 381 D) D)) D) D) (E (J 629 D) D)) (E (J 827 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk106 : (State.search 575 744 67 3).Closed :=
  checkCertificate_sound cert_chunk106 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk107 : Certificate := (P (P (P (P (S (State.search 575 744 67 3) chunk106) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 285 D) D)) D) D) D) (E (J 387 D) D)) D) D) (E (J 563 D) D)) D) (E (J 853 D) D)) D) D) (E (J 6897 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 339 D) D)) D) D) D) (E (J 491 D) D)) D) D) (E (J 813 D) D)) D) (E (J 1599 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk107 : (State.search 575 744 59 3).Closed :=
  checkCertificate_sound cert_chunk107 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk108 : Certificate := (P (P (P (P (P (P (S (State.search 575 744 59 3) chunk107) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) (E (J 269 D) D)) D) (E (J 287 D) D)) D) D) D) D) D) D) (E (J 399 D) D)) D) (E (J 457 D) D)) (E (J 495 D) D)) D) (E (J 603 D) D)) (E (J 681 D) D)) D) (E (J 941 D) D)) D) D) D) (E (J 6863 D) D))) D)) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 335 D) D)) D) (E (J 351 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 423 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 559 D) D)) (E (J 593 D) D)) D) D) (E (J 739 D) D)) D) (E (J 897 D) D)) D) D) D) D) D) D) (E (J 6797 D) D))) (E (J 115 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk108 : (State.search 575 744 47 3).Closed :=
  checkCertificate_sound cert_chunk108 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk109 : Certificate := (P (P (P (S (State.search 25 31 29 4) chunk104) D) D) (E (J 31 (P (P (P (P (P (P (P (S (State.search 575 744 47 3) chunk108) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 661 D) D)) (E (J 689 D) D)) D) D) (E (J 795 D) D)) D) D) (E (J 951 D) D)) D) (E (J 1103 D) D)) D) D) (E (J 1487 D) D)) D) D) (E (J 2375 D) D)) (E (J 3005 D) D)) D) D) D)) (E (J 153 D) D))) (E (J 167 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 2475 D) D)) (E (J 2919 D) D)) D) D) (E (J 6671 D) D)) D) D)) (E (J 187 D) D))) D) (E (J 297 D) (E (J 379 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 139 D) D)) D) (E (J 191 D) D)) (E (J 243 D) D)) D) (E (J 651 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk109 : (State.search 25 31 23 4).Closed :=
  checkCertificate_sound cert_chunk109 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk110 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 161 D) D)) D) D) (E (J 171 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 299 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 207 D) D)) (E (J 213 D) D)) D) D) (E (J 229 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) D) (E (J 315 D) D)) D) (E (J 351 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk110 : (State.search 475 620 107 3).Closed :=
  checkCertificate_sound cert_chunk110 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk111 : Certificate := (P (P (P (P (P (S (State.search 475 620 107 3) chunk110) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) (E (J 403 D) D)) (E (J 431 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) (E (J 261 D) D)) D) (E (J 279 D) D)) D) D) D) D) D) D) (E (J 381 D) D)) D) (E (J 435 D) D)) (E (J 471 D) D)) D) (E (J 567 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) D) D) D) (E (J 259 D) D)) (E (J 267 D) D)) D) D) (E (J 293 D) D)) D) (E (J 315 D) D)) D) D) D) D) D) D) (E (J 451 D) D)) D) (E (J 529 D) D)) (E (J 581 D) D)) D) (E (J 735 D) D)) (E (J 855 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk111 : (State.search 475 620 97 3).Closed :=
  checkCertificate_sound cert_chunk111 _ (by decide +kernel)

end OddCofactor15
