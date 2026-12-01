import OddValuation17.Certificate044

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk360 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 145 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 161 D) D)) D) D) (E (J 171 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 179 D) D)) (E (J 183 D) D)) D) D) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 299 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk360 : (State.search 475 620 109 3).Closed :=
  checkCertificate_sound cert_chunk360 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk361 : Certificate := (P (P (P (S (State.search 475 620 109 3) chunk360) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 189 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 213 D) D)) D) D) (E (J 229 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) D) (E (J 315 D) D)) D) (E (J 351 D) (E (J 361 D) D))) (E (P (P D D) (E (J 363 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) (E (J 403 D) (E (J 417 D) D))) (E (J 431 D) (E (J 449 D) D))) D) (E (P (P (P (P (P D (E (J 369 D) D)) D) (E (J 417 D) D)) (E (J 449 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk361 : (State.search 475 620 103 3).Closed :=
  checkCertificate_sound cert_chunk361 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk362 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 259 D) D)) (E (J 267 D) D)) D) D) (E (J 293 D) D)) D) (E (J 315 D) D)) D) D) D) D) D) D) (E (J 451 D) D)) D) (E (J 529 D) (E (J 553 D) D))) (E (J 581 D) (E (J 613 D) D))) D) (E (J 735 D) (E (J 789 D) D))) (E (J 855 D) (E (J 933 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 475 D) D)) D) (E (J 561 D) D)) (E (J 619 D) D)) D) (E (J 797 D) D)) (E (J 939 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk362 : (State.power 475 620 97 1 2).Closed :=
  checkCertificate_sound cert_chunk362 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk363 : Certificate := (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) (E (J 229 D) D)) D) D) (E (J 241 D) D)) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 285 D) D)) (E (J 293 D) D)) D) D) D) D) (E (J 341 D) D)) (E (J 353 D) D)) D) D) (E (J 399 D) D)) D) (E (J 441 D) D)) D) D) D) D) D) D) (E (J 773 D) (E (J 821 D) D))) D) (E (J 1029 D) (E (J 1125 D) D))) (E (J 1247 D) (E (J 1397 D) D))) D) (E (J 2261 D) (E (J 2867 D) D))) (E (J 3971 D) (E (J 6461 D) D))) D)) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 855 D) D)) D) (E (J 1181 D) D)) (E (J 1477 D) D)) D) (E (J 3151 D) D)) (E (J 7875 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk363 : (State.power 475 620 89 1 2).Closed :=
  checkCertificate_sound cert_chunk363 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk364 : Certificate := (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 235 D) D)) D) (E (J 241 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 299 D) D)) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 369 D) D)) (E (J 383 D) D)) D) D) D) D) (E (J 469 D) D)) (E (J 493 D) D)) D) D) (E (J 589 D) D)) D) (E (J 685 D) D)) D) D) D) D) D) D) (E (J 2037 D) (E (J 2421 D) D))) D) (E (J 5927 D) (E (J 11719 D) D)))) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 643 D) D)) D) (E (J 761 D) D)) D) D) D) D) D) D) (E (J 2879 D) D)) D) (E (J 39509 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk364 : (State.power 475 620 83 1 2).Closed :=
  checkCertificate_sound cert_chunk364 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk365 : Certificate := (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 231 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 275 D) D)) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 387 D) D)) D) D) (E (J 425 D) D)) D) D) (E (J 477 D) D)) (E (J 497 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 701 D) D)) D) D) (E (J 913 D) D)) D) (E (J 1169 D) D)) D) D) D) D) D) D)) (E (J 115 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1069 D) D)) D) (E (J 1433 D) D)) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk365 : (State.power 475 620 79 1 2).Closed :=
  checkCertificate_sound cert_chunk365 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk366 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 475 620 103 3) chunk361) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) (E (J 261 D) D)) D) (E (J 279 D) D)) D) D) D) D) D) D) (E (J 381 D) D)) D) (E (J 435 D) (E (J 453 D) D))) (E (J 471 D) (E (J 491 D) D))) D) (E (J 567 D) (E (J 599 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 397 D) D)) D) (E (J 455 D) D)) (E (J 493 D) D)) D) (E (J 599 D) D)) D))) D) (S (State.power 475 620 97 1 2) chunk362)) D) D) D) (S (State.power 475 620 89 1 2) chunk363)) D) D) (S (State.power 475 620 83 1 2) chunk364)) D) (S (State.power 475 620 79 1 2) chunk365)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk366 : (State.search 475 620 77 3).Closed :=
  checkCertificate_sound cert_chunk366 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk367 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 263 D) D)) D) D) (E (J 271 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 285 D) D)) D) D) (E (J 295 D) D)) D) (E (J 301 D) D)) (E (J 305 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) (E (J 339 D) D)) D) D) D) D) D) (E (J 375 D) D)) (E (J 383 D) D)) D) (E (J 399 D) D)) (E (J 407 D) D)) D) D) D) D) (E (J 463 D) D)) (E (J 475 D) D)) D) D) (E (J 523 D) D)) D) D) (E (J 587 D) D)) D) (E (J 643 D) D)) D) D) (E (J 755 D) D)) D) D) (E (J 933 D) D)) (E (J 1017 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk367 : (State.search 34675 45880 145 2).Closed :=
  checkCertificate_sound cert_chunk367 _ (by decide +kernel)

end OddValuation17
