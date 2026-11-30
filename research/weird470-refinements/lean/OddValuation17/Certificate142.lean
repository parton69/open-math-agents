import OddValuation17.Certificate141

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1136 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 339 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) D) D) D) (E (J 375 D) D)) (E (J 377 D) D)) D) (E (J 385 D) D)) D) D) (E (J 397 D) D)) (E (J 401 D) D)) D) D) (E (J 415 D) D)) D) D) (E (J 431 D) D)) D) D) (E (J 449 D) D)) D) D) D) D) (E (J 485 D) D)) (E (J 495 D) D)) D) D) (E (J 521 D) D)) D) (E (J 543 D) D)) (E (J 555 D) D)) D) (E (J 581 D) D)) D) D) D) D) D) (E (J 681 D) D)) D) D) D) D) D) (E (J 843 D) D)) (E (J 881 D) D)) D) (E (J 971 D) D)) (E (J 1025 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1136 : (State.search 255595 338688 191 2).Closed :=
  checkCertificate_sound cert_chunk1136 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1137 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 469 D) D)) D) (E (J 477 D) D)) (E (J 483 D) D)) D) (E (J 493 D) D)) D) D) D) D) D) D) (E (J 533 D) D)) D) D) D) D) (E (J 571 D) D)) (E (J 579 D) D)) D) (E (J 595 D) D)) D) D) (E (J 625 D) D)) (E (J 637 D) D)) D) D) (E (J 673 D) D)) D) D) (E (J 715 D) D)) D) D) (E (J 767 D) D)) D) D) D) D) (E (J 877 D) D)) (E (J 905 D) D)) D) D) (E (J 1003 D) D)) D) (E (J 1083 D) D)) (E (J 1131 D) D)) D) (E (J 1241 D) D)) D) D) D) D) D) (E (J 1811 D) D)) D) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1137 : (State.search 234515 311040 201 2).Closed :=
  checkCertificate_sound cert_chunk1137 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1138 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 2635 3456 103 3) chunk1134) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 266135 352512 183 2) chunk1135) (E (J 915 D) D)) (E (J 971 D) D)) D) D) (E (J 1193 D) D)) D) D) (E (J 1585 D) D)) D) (E (J 2061 D) D)) D) D) (E (J 3969 D) D)) D) D) (E (J 2321411 D) D))) D)) D) (E (J 159 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 255595 338688 191 2) chunk1136) D) D) D) D) (E (J 1455 D) D)) (E (J 1597 D) D)) D) D) (E (J 2307 D) D)) D) D) (E (J 4409 D) D)) D) (E (J 12393 D) D)) D)) D)) D) D) D) (E (J 187 (P (P (P (P (P (P (S (State.search 234515 311040 201 2) chunk1137) (E (J 3737 D) D)) (E (J 4611 D) D)) D) (E (J 8917 D) D)) (E (J 17191 D) D)) D)) D)) D) D) (E (J 221 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 753 D) D)) D) (E (J 777 D) D)) (E (J 789 D) D)) D) (E (J 815 D) D)) D) D) D) D) D) D) (E (J 935 D) D)) D) D) D) D) (E (J 1053 D) D)) (E (J 1081 D) D)) D) (E (J 1145 D) D)) D) D) (E (J 1259 D) D)) (E (J 1303 D) D)) D) D) (E (J 1465 D) D)) D) D) (E (J 1683 D) D)) D) D) (E (J 1995 D) D)) D) D) D) D) (E (J 2971 D) D)) (E (J 3313 D) D)) D) D) (E (J 5139 D) D)) D) (E (J 8339 D) D)) (E (J 12253 D) D)) D) (E (J 340159 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1138 : (State.search 2635 3456 83 3).Closed :=
  checkCertificate_sound cert_chunk1138 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1139 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2635 3456 83 3) chunk1138) D) (E (J 257 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1165 D) D)) D) D) D) D) D) D) (E (J 1379 D) D)) D) (E (J 1459 D) D)) (E (J 1505 D) D)) D) (E (J 1605 D) D)) D) D) D) D) D) D) (E (J 2139 D) D)) D) D) D) D) (E (J 2879 D) D)) (E (J 3103 D) D)) D) (E (J 3689 D) D)) D) D) (E (J 5225 D) D)) (E (J 6095 D) D)) D) D) (E (J 12569 D) D)) D) D)) D)) D) D) (E (J 349 D) (E (J 375 D) D))) (E (J 403 D) (E (J 439 D) D))) D) (E (J 609 D) (E (J 703 D) D))) D) D) (E (J 5183 D) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 233 D) D)) D) D) (E (J 287 D) D)) D) (E (J 347 D) D)) D) D) (E (J 541 D) D)) (E (J 683 D) D)) D) (E (J 1583 D) D)) D)) (E (J 63 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1139 : (State.power 85 108 31 1 3).Closed :=
  checkCertificate_sound cert_chunk1139 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1140 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 221 D) D)) D) D) D) D) D) (E (J 237 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 227 D) D)) D) D) D) D) D) (E (J 243 D) D)) (E (J 245 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 229 D) D)) D) D) D) D) D) (E (J 245 D) D)) (E (J 249 D) D)) D) (E (J 255 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 231 D) D)) D) D) D) D) D) (E (J 245 D) D)) D) D) D) D) D) (E (J 265 D) D)) (E (J 267 D) D)) D) (E (J 275 D) D)) (E (J 279 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1140 : (State.search 2465 3240 181 3).Closed :=
  checkCertificate_sound cert_chunk1140 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1141 : Certificate := (P (P (P (P (P (S (State.search 2465 3240 181 3) chunk1140) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 311 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) D) (E (J 239 D) D)) (E (J 241 D) D)) D) (E (J 245 D) D)) D) D) D) D) D) (E (J 263 D) D)) D) D) D) D) D) (E (J 283 D) D)) (E (J 287 D) D)) D) (E (J 297 D) D)) (E (J 301 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 337 D) D)) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1141 : (State.search 2465 3240 171 3).Closed :=
  checkCertificate_sound cert_chunk1141 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1142 : Certificate := (P (P (P (P (S (State.search 2465 3240 171 3) chunk1141) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 241 D) D)) D) D) (E (J 247 D) D)) D) (E (J 251 D) D)) (E (J 253 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 277 D) D)) D) D) D) D) D) (E (J 301 D) D)) (E (J 305 D) D)) D) (E (J 315 D) D)) (E (J 321 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 361 D) D)) D) D) (E (J 389 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 247 D) D)) (E (J 249 D) D)) D) D) (E (J 255 D) D)) D) (E (J 261 D) D)) (E (J 263 D) D)) D) (E (J 269 D) D)) D) D) D) D) D) (E (J 289 D) D)) D) D) D) D) D) (E (J 315 D) D)) (E (J 319 D) D)) D) (E (J 331 D) D)) (E (J 337 D) D)) D) D) D) D) (E (J 373 D) D)) (E (J 383 D) D)) D) D) (E (J 413 D) D)) D) D) (E (J 451 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1142 : (State.search 2465 3240 163 3).Closed :=
  checkCertificate_sound cert_chunk1142 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1143 : Certificate := (P (P (P (P (P (P (S (State.search 2465 3240 163 3) chunk1142) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) (E (J 261 D) D)) (E (J 265 D) D)) D) D) (E (J 273 D) D)) D) (E (J 277 D) D)) (E (J 281 D) D)) D) (E (J 287 D) D)) D) D) D) D) D) (E (J 309 D) D)) D) D) D) D) D) (E (J 339 D) D)) (E (J 345 D) D)) D) (E (J 359 D) D)) (E (J 365 D) D)) D) D) D) D) (E (J 409 D) D)) (E (J 419 D) D)) D) D) (E (J 457 D) D)) D) D) (E (J 505 D) D)) D) (E (J 545 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) D) D) D) (E (J 281 D) D)) (E (J 283 D) D)) D) D) (E (J 293 D) D)) D) (E (J 299 D) D)) (E (J 303 D) D)) D) (E (J 309 D) D)) D) D) D) D) D) (E (J 337 D) D)) D) D) D) D) D) (E (J 371 D) D)) (E (J 379 D) D)) D) (E (J 395 D) D)) (E (J 403 D) D)) D) D) D) D) (E (J 457 D) D)) (E (J 469 D) D)) D) D) (E (J 515 D) D)) D) D) (E (J 577 D) D)) D) (E (J 631 D) D)) D) D) (E (J 739 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1143 : (State.search 2465 3240 151 3).Closed :=
  checkCertificate_sound cert_chunk1143 _ (by decide +kernel)

end OddValuation17
