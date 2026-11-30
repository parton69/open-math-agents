import OddHighExponent.Certificate037

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk304 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 107 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 177 D) D)) (E (J 191 D) D)) D) (E (J 225 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 163 D) D)) D) D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 257 D) D)) D) D) (E (J 411 D) D)) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 177 D) D)) D) D) (E (J 207 D) D)) D) (E (J 237 D) D)) D) D) (E (J 313 D) D)) (E (J 355 D) D)) D) (E (J 503 D) D)) D) D) (E (J 1845 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk304 : (State.search 34727 44688 53 3).Closed :=
  checkCertificate_sound cert_chunk304 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk305 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 187 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 221 D) D)) (E (J 243 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 213 D) D)) D) (E (J 245 D) D)) D) D) (E (J 327 D) D)) (E (J 373 D) D)) D) (E (J 541 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk305 : (State.search 31339 40432 61 3).Closed :=
  checkCertificate_sound cert_chunk305 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk306 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 31339 40432 61 3) chunk305) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 171 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 241 D) D)) D) (E (J 283 D) D)) D) D) (E (J 397 D) D)) (E (J 469 D) D)) D) (E (J 767 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 219 D) D)) (E (J 227 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 327 D) D)) D) D) (E (J 443 D) D)) D) (E (J 605 D) D)) D) D) (E (J 1597 D) D)) (E (J 4073 D) D))) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 327 D) D)) D) (E (J 365 D) D)) (E (J 389 D) D)) D) (E (J 453 D) D)) (E (J 495 D) D)) D) (E (J 619 D) D)) D) D) D) (E (J 1433 D) D)) D) D)) D)) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 889 D) D)) D) (E (J 1247 D) D)) (E (J 1581 D) D)) D) (E (J 3671 D) D)) (E (J 12189 D) D))) D)) (E (J 111 (P (P (P (P (P (P D D) D) D) D) D) (E (J 63809 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk306 : (State.search 31339 40432 41 3).Closed :=
  checkCertificate_sound cert_chunk306 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk307 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P D (E (J 147 D) D)) D) (E (J 155 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 213 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 303 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 219 D) D)) (E (J 227 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 325 D) D)) D) D) (E (J 441 D) D)) D) (E (J 603 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 237 D) D)) (E (J 249 D) D)) D) (E (J 277 D) D)) D) D) D) (E (J 373 D) D)) D) D) (E (J 531 D) D)) D) (E (J 781 D) D)) D) D) (E (J 3975 D) D)) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 257 D) D)) (E (J 267 D) D)) D) (E (J 297 D) D)) (E (J 315 D) D)) D) (E (J 361 D) D)) D) D) D) (E (J 539 D) D)) D) D) (E (J 949 D) D)) D) (E (J 2225 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk307 : (State.search 26257 34048 67 3).Closed :=
  checkCertificate_sound cert_chunk307 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk308 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 847 1064 47 4) chunk302) D) (E (P (P (P (P (S (State.search 36421 46816 53 3) chunk303) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 279 D) D)) D) (E (J 337 D) D)) D) D) (E (J 515 D) D)) (E (J 639 D) D)) D) (E (J 1361 D) D)) D)) D)) D) D)) (E (P (P (P (P (P (S (State.search 34727 44688 53 3) chunk304) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 239 D) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 405 D) D)) D) (E (J 537 D) D)) D) D) (E (J 1197 D) D)) (E (J 2197 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 271 D) D)) D) (E (J 297 D) D)) (E (J 311 D) D)) D) (E (J 351 D) D)) (E (J 377 D) D)) D) (E (J 445 D) D)) D) D) D) (E (J 751 D) D)) D) D) (E (J 1891 D) D)) D)) D)) D)) D) (E (P (S (State.search 31339 40432 41 3) chunk306) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 26257 34048 67 3) chunk307) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 361 D) D)) D) (E (J 407 D) D)) (E (J 439 D) D)) D) (E (J 521 D) D)) (E (J 577 D) D)) D) (E (J 753 D) D)) D) D) D) (E (J 2441 D) D)) D)) D)) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 449 D) D)) D) (E (J 525 D) D)) (E (J 577 D) D)) D) (E (J 727 D) D)) (E (J 845 D) D)) D) (E (J 1281 D) D)) D) D) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P (P D D) D) D) D) (E (J 2935 D) D)) D) (E (J 53233 D) D))) D)) D) D) (E (J 145 D) D)) D) (E (J 205 D) D)) (E (J 265 D) D)) D) (E (J 849 D) (E (J 2153 D) D)))) (E (J 35 (P (P D D) (E (J 5965 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk308 : (State.search 847 1064 31 4).Closed :=
  checkCertificate_sound cert_chunk308 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk309 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 179 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P D (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 235 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 289 D) D)) D) D) D) (E (J 393 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 263 D) D)) D) (E (J 289 D) D)) (E (J 307 D) D)) D) (E (J 349 D) D)) D) D) D) (E (J 515 D) D)) D) D) (E (J 881 D) D)) D) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 339 D) D)) (E (J 359 D) D)) D) (E (J 413 D) D)) (E (J 447 D) D)) D) (E (J 547 D) D)) D) D) D) (E (J 1097 D) D)) D) D) (E (J 9199 D) D))) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 389 D) D)) (E (J 415 D) D)) D) (E (J 489 D) D)) (E (J 539 D) D)) D) (E (J 691 D) D)) D) D) D) (E (J 1883 D) D)) D) D)) D)) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P D (E (J 483 D) D)) D) (E (J 573 D) D)) (E (J 635 D) D)) D) (E (J 823 D) D)) (E (J 977 D) D)) D) (E (J 1615 D) D)) D) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk309 : (State.search 24563 31920 63 3).Closed :=
  checkCertificate_sound cert_chunk309 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk310 : Certificate := (E (J 15 (P (P (P (P (P (P (P (S (State.search 847 1064 31 4) chunk308) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 24563 31920 63 3) chunk309) (E (J 105 (P (P (P (P (P (P D D) D) (E (J 1613 D) D)) D) (E (J 3361 D) D)) (E (J 7835 D) D))) D)) (E (J 111 (P (P (P (P D D) D) D) (E (J 13735 D) D))) D)) D) D) (E (J 141 D) D)) D) D) (E (J 215 D) D)) D) (E (J 369 D) D)) (E (J 627 D) D)) D)) (E (J 39 (P D (E (J 2249 D) D))) D))) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) (E (J 137 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 197 D) D)) D) (E (J 223 D) D)) D) D) (E (J 291 D) D)) (E (J 327 D) D)) D) (E (J 449 D) D)) D) D) (E (J 1293 D) D)) (E (J 4435 D) D))) (E (J 65 D) D))) D) (E (J 119 D) (E (J 175 D) (E (J 179 D) D)))) (E (J 409 D) D))) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 65 D) D)) D) D)) (E (P (P (P D (E (J 71 D) D)) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 107 D) D)) (E (J 121 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P D D) D) (E (J 163 D) D)) D) (E (J 239 D) D)) (E (J 325 D) D)) D) (E (J 2031 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P D (E (J 157 D) D)) D) D) (E (J 251 D) D)) D) (E (J 495 D) D)) (E (J 1097 D) D))) D)) D) D) (E (J 59 D) D)) D) (E (J 129 D) (E (J 199 D) D))) (E (J 569 D) D))) (E (J 15 (P (P (P (P (P D D) (E (J 59 D) D)) D) (E (J 131 D) D)) (E (J 591 D) D))) (E (J 15 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk310 : (State.power 7 8 11 2 4).Closed :=
  checkCertificate_sound cert_chunk310 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk311 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 107 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) (E (J 189 D) D)) (E (J 241 D) D)) D) (E (J 635 D) (E (J 1159 D) D))) D)) (E (J 35 (P (P (P D (E (J 319 D) D)) D) (E (J 1769 D) D))) D))) (E (P (P (P (P D (E (P D D) D)) D) D) (E (J 35 (P (P (P (P D (E (J 243 D) D)) (E (J 333 D) D)) D) (E (J 2357 D) D))) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk311 : (State.search 1127 1368 29 4).Closed :=
  checkCertificate_sound cert_chunk311 _ (by decide +kernel)

end OddHighExponent
