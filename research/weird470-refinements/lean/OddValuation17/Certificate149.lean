import OddValuation17.Certificate148

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1192 : Certificate := (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 355 D) D)) D) D) (E (J 367 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 395 D) D)) D) D) (E (J 413 D) D)) D) (E (J 427 D) D)) (E (J 433 D) D)) D) (E (J 449 D) D)) D) D) D) D) D) (E (J 507 D) D)) D) D) D) D) D) (E (J 593 D) D)) (E (J 611 D) D)) D) (E (J 653 D) D)) (E (J 677 D) D)) D) D) D) D) (E (J 841 D) D)) (E (J 887 D) D)) D) D) (E (J 1071 D) D)) D) D) (E (J 1375 D) D)) D) (E (J 1719 D) D)) D) D) (E (J 2871 D) D)) D) D) (E (J 10321 D) D)) (E (J 116417 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1192 : (State.power 5135 6720 83 1 2).Closed :=
  checkCertificate_sound cert_chunk1192 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1193 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 179 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) (E (J 193 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 199 D) D)) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) (E (J 229 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 257 D) D)) (E (J 263 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1193 : (State.search 4745 6216 139 3).Closed :=
  checkCertificate_sound cert_chunk1193 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1194 : Certificate := (P (P (P (P (S (State.search 4745 6216 139 3) chunk1193) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 193 D) D)) D) D) D) D) (E (J 205 D) D)) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 227 D) D)) D) (E (J 235 D) D)) D) D) (E (J 247 D) D)) D) D) (E (J 265 D) D)) (E (J 271 D) D)) D) D) D) D) (E (J 311 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) D) (E (J 205 D) D)) (E (J 207 D) D)) D) D) D) D) (E (J 221 D) D)) (E (J 223 D) D)) D) D) (E (J 233 D) D)) D) D) (E (J 245 D) D)) D) (E (J 255 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 291 D) D)) (E (J 297 D) D)) D) D) D) D) (E (J 347 D) D)) (E (J 361 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1194 : (State.search 4745 6216 131 3).Closed :=
  checkCertificate_sound cert_chunk1194 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1195 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 4745 6216 131 3) chunk1194) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 209 D) D)) (E (J 211 D) D)) D) (E (J 215 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 233 D) D)) (E (J 235 D) D)) D) D) (E (J 247 D) D)) D) D) (E (J 261 D) D)) D) (E (J 271 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 311 D) D)) (E (J 321 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 395 D) D)) D) D) (E (J 455 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 229 D) D)) D) D) D) D) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 261 D) D)) (E (J 265 D) D)) D) (E (J 273 D) D)) (E (J 277 D) D)) D) D) D) D) (E (J 301 D) D)) (E (J 305 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 349 D) D)) D) (E (J 367 D) D)) D) D) (E (J 401 D) D)) D) D) (E (J 447 D) D)) (E (J 465 D) D)) D) D) D) D) (E (J 599 D) D)) (E (J 639 D) D)) D) D) (E (J 811 D) D)) D) (E (J 1007 D) D)) D) D) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1195 : (State.search 4745 6216 113 3).Closed :=
  checkCertificate_sound cert_chunk1195 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1196 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) D) (E (J 241 D) D)) (E (J 243 D) D)) D) (E (J 247 D) D)) D) D) D) D) D) (E (J 263 D) D)) D) D) D) D) D) (E (J 285 D) D)) (E (J 289 D) D)) D) (E (J 299 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 333 D) D)) (E (J 339 D) D)) D) D) (E (J 363 D) D)) D) D) (E (J 393 D) D)) D) (E (J 417 D) D)) D) D) (E (J 461 D) D)) D) D) (E (J 523 D) D)) (E (J 547 D) D)) D) D) D) D) (E (J 743 D) D)) (E (J 805 D) D)) D) D) (E (J 1099 D) D)) D) (E (J 1489 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1196 : (State.search 517205 683760 119 2).Closed :=
  checkCertificate_sound cert_chunk1196 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1197 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 245 D) D)) D) (E (J 251 D) D)) (E (J 253 D) D)) D) (E (J 257 D) D)) D) D) D) D) D) (E (J 277 D) D)) D) D) D) D) D) (E (J 299 D) D)) (E (J 305 D) D)) D) (E (J 315 D) D)) (E (J 319 D) D)) D) D) D) D) (E (J 353 D) D)) (E (J 361 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 421 D) D)) D) (E (J 449 D) D)) D) D) (E (J 501 D) D)) D) D) (E (J 573 D) D)) (E (J 603 D) D)) D) D) D) D) (E (J 849 D) D)) (E (J 933 D) D)) D) D) (E (J 1351 D) D)) D) (E (J 1995 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1197 : (State.search 507715 671328 127 2).Closed :=
  checkCertificate_sound cert_chunk1197 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1198 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) (E (J 275 D) D)) (E (J 279 D) D)) D) (E (J 285 D) D)) D) D) D) D) D) (E (J 307 D) D)) D) D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) (E (J 355 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 403 D) D)) (E (J 413 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 495 D) D)) D) (E (J 535 D) D)) D) D) (E (J 611 D) D)) D) D) (E (J 721 D) D)) (E (J 771 D) D)) D) D) D) D) (E (J 1225 D) D)) (E (J 1403 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1198 : (State.search 488735 646464 135 2).Closed :=
  checkCertificate_sound cert_chunk1198 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1199 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 261 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 275 D) D)) D) D) (E (J 285 D) D)) D) (E (J 291 D) D)) (E (J 293 D) D)) D) (E (J 301 D) D)) D) D) D) D) D) (E (J 325 D) D)) D) D) D) D) D) (E (J 359 D) D)) (E (J 365 D) D)) D) (E (J 381 D) D)) (E (J 389 D) D)) D) D) D) D) (E (J 437 D) D)) (E (J 449 D) D)) D) D) (E (J 491 D) D)) D) D) (E (J 547 D) D)) D) (E (J 595 D) D)) D) D) (E (J 691 D) D)) D) D) (E (J 837 D) D)) (E (J 903 D) D)) D) D) D) D) (E (J 1597 D) D)) (E (J 1915 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1199 : (State.search 479245 634032 137 2).Closed :=
  checkCertificate_sound cert_chunk1199 _ (by decide +kernel)

end OddValuation17
