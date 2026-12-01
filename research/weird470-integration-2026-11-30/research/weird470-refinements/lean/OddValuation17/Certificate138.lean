import OddValuation17.Certificate137

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1104 : Certificate := (P (P (P (P (P (P (S (State.search 3655 4752 59 3) chunk1102) D) D) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 193715 256608 187 2) chunk1103) D) D) (E (J 989 D) D)) (E (J 1053 D) D)) D) D) (E (J 1321 D) D)) D) D) (E (J 1817 D) D)) D) (E (J 2473 D) D)) D) D) (E (J 5839 D) D)) D) D)) (E (J 161 D) D))) D) D) (E (J 239 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 751 D) D)) D) (E (J 769 D) D)) (E (J 779 D) D)) D) D) D) D) (E (J 835 D) D)) D) D) (E (J 875 D) D)) D) D) D) D) D) D) (E (J 991 D) D)) D) (E (J 1031 D) D)) (E (J 1053 D) D)) D) (E (J 1101 D) D)) D) D) D) D) D) D) (E (J 1329 D) D)) D) D) D) D) (E (J 1583 D) D)) (E (J 1647 D) D)) D) (E (J 1799 D) D)) D) D) (E (J 2101 D) D)) (E (J 2229 D) D)) D) D) (E (J 2745 D) D)) D) D) (E (J 3627 D) D)) D) D) (E (J 5463 D) D)) D) D) D) D) (E (J 54379 D) D))) (E (J 267 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1104 : (State.search 3655 4752 47 3).Closed :=
  checkCertificate_sound cert_chunk1104 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1105 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 139 D) D)) D) D) D) D) D) D) (E (J 161 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 167 D) D)) D) (E (J 175 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 195 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1105 : (State.search 3485 4536 101 3).Closed :=
  checkCertificate_sound cert_chunk1105 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1106 : Certificate := (P (P (P (P (P (P (S (State.search 3485 4536 101 3) chunk1105) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) (E (J 151 D) D)) D) D) (E (J 159 D) D)) D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 199 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 239 D) D)) (E (J 249 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) D) D) (E (J 173 D) D)) (E (J 177 D) D)) D) D) (E (J 187 D) D)) D) (E (J 197 D) D)) D) D) D) D) D) D) (E (J 243 D) D)) D) (E (J 263 D) D)) (E (J 275 D) D)) D) (E (J 305 D) D)) (E (J 325 D) D)) D) (E (J 373 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1106 : (State.search 3485 4536 89 3).Closed :=
  checkCertificate_sound cert_chunk1106 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1107 : Certificate := (P (P (P (P (P (S (State.search 3485 4536 89 3) chunk1106) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) (E (J 183 D) D)) D) D) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) (E (J 221 D) D)) D) (E (J 233 D) D)) D) D) D) D) D) D) (E (J 301 D) D)) D) (E (J 333 D) D)) (E (J 353 D) D)) D) (E (J 405 D) D)) (E (J 439 D) D)) D) (E (J 533 D) D)) D) D) D) (E (J 1047 D) D)) D) D) D)) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 179 D) D)) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) D) D) (E (J 229 D) D)) (E (J 235 D) D)) D) D) (E (J 255 D) D)) D) (E (J 271 D) D)) D) D) D) D) D) D) (E (J 367 D) D)) D) (E (J 417 D) D)) (E (J 449 D) D)) D) (E (J 537 D) D)) (E (J 597 D) D)) D) (E (J 787 D) D)) D) D) D) (E (J 2837 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1107 : (State.search 3485 4536 79 3).Closed :=
  checkCertificate_sound cert_chunk1107 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1108 : Certificate := (P (P (P (P (S (State.search 3485 4536 79 3) chunk1107) D) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 257 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 299 D) D)) (E (J 309 D) D)) D) D) (E (J 345 D) D)) D) (E (J 377 D) D)) D) D) D) D) D) D) (E (J 591 D) D)) D) (E (J 731 D) D)) (E (J 835 D) D)) D) (E (J 1195 D) D)) (E (J 1547 D) D)) D) (E (J 4125 D) D)) D)) D)) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 219 D) D)) D) D) (E (J 229 D) D)) D) D) (E (J 241 D) D)) D) (E (J 249 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 283 D) D)) (E (J 291 D) D)) D) D) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) (E (J 397 D) D)) D) (E (J 439 D) D)) D) D) D) D) D) D) (E (J 765 D) D)) D) (E (J 1013 D) D)) (E (J 1225 D) D)) D) (E (J 2191 D) D)) (E (J 3759 D) D)) D)) (E (J 99 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1108 : (State.search 3485 4536 71 3).Closed :=
  checkCertificate_sound cert_chunk1108 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1109 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 259 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) (E (J 281 D) D)) D) (E (J 287 D) D)) (E (J 289 D) D)) D) (E (J 297 D) D)) D) D) D) D) D) (E (J 321 D) D)) D) D) D) D) D) (E (J 353 D) D)) (E (J 359 D) D)) D) (E (J 373 D) D)) (E (J 381 D) D)) D) D) D) D) (E (J 427 D) D)) (E (J 439 D) D)) D) D) (E (J 481 D) D)) D) D) (E (J 533 D) D)) D) (E (J 579 D) D)) D) D) (E (J 669 D) D)) D) D) (E (J 803 D) D)) (E (J 865 D) D)) D) D) D) D) (E (J 1479 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1109 : (State.search 212585 281232 139 2).Closed :=
  checkCertificate_sound cert_chunk1109 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1110 : Certificate := (P (P (P (P (P (S (State.search 3485 4536 71 3) chunk1108) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 265 D) D)) (E (J 269 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 301 D) D)) D) (E (J 315 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 371 D) D)) (E (J 385 D) D)) D) D) D) D) (E (J 471 D) D)) (E (J 495 D) D)) D) D) (E (J 593 D) D)) D) (E (J 691 D) D)) D) D) D) D) D) D) (E (J 2087 D) D)) D) (E (J 6369 D) D))) (E (J 109 D) D))) D) D) (E (J 125 (P (P (P (P (P (P (S (State.search 212585 281232 139 2) chunk1109) (E (J 1749 D) D)) D) D) (E (J 4175 D) D)) D) (E (J 1163265 D) D))) (E (J 131 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1110 : (State.search 3485 4536 61 3).Closed :=
  checkCertificate_sound cert_chunk1110 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1111 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 277 D) D)) (E (J 279 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 301 D) D)) D) D) D) D) (E (J 317 D) D)) (E (J 319 D) D)) D) D) (E (J 331 D) D)) D) (E (J 339 D) D)) (E (J 345 D) D)) D) (E (J 353 D) D)) D) D) D) D) D) (E (J 389 D) D)) D) D) D) D) D) (E (J 437 D) D)) (E (J 447 D) D)) D) (E (J 469 D) D)) (E (J 481 D) D)) D) D) D) D) (E (J 559 D) D)) (E (J 579 D) D)) D) D) (E (J 651 D) D)) D) D) (E (J 753 D) D)) D) (E (J 847 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1111 : (State.search 205615 272160 159 2).Closed :=
  checkCertificate_sound cert_chunk1111 _ (by decide +kernel)

end OddValuation17
